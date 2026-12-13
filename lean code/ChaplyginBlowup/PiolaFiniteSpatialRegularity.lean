import ChaplyginBlowup.FixedProjectionLocalProducts
import ChaplyginBlowup.SlabHighCoefficientProduct
import ChaplyginBlowup.SpatialWeakTranslationOperator
import ChaplyginBlowup.SpatialPiolaEquation
import ChaplyginBlowup.PhysicalMassProjection

/-! The fixed-label Piola equation needs bounded coefficient derivatives
for its low-order difference quotient. At higher orders the differentiated
coefficients are only paired with solution derivatives in admissible
Sobolev products. The fields are the original Piola multipliers. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

/-- The product on its natural L² domain. Only admissible pairs enter the
finite-order projected equation and its differentiated commutators. -/
def piolaSlabProduct {T : ℝ} (A : SpaceTime → Space →L[ℝ] Space) (u : spaceFirstL2 T) :
    spaceFirstL2 T :=
  open Classical in
  if h : slabProductMemLp A u then slabProduct A u h else 0

theorem piolaSlabProduct_eq_of_memLp {T : ℝ} {A : SpaceTime → Space →L[ℝ] Space}
    {u : spaceFirstL2 T} (h : slabProductMemLp A u) :
    piolaSlabProduct A u = slabProduct A u h := dif_pos h

def piolaSpatialProductOperator {T : ℝ} (hT : 0 ≤ T)
    (G D : List Space → SpaceTime → Space →L[ℝ] Space) (l : List Space)
    (u : spaceFirstL2 T) : spaceFirstL2 T :=
  piolaSlabProduct (G l) u +
    (timeBackwardIntegral (E := Space) hT).compLpL 2 (volume : Measure Space)
      (piolaSlabProduct (D l) u)

theorem piolaSpatialProductOperator_eq_bounded {T : ℝ} (hT : 0 ≤ T)
    {G D : List Space → SpaceTime → Space →L[ℝ] Space} {l : List Space}
    (hG : MemLp (G l) ∞ (labelSlabMeasure T)) (hD : MemLp (D l) ∞ (labelSlabMeasure T))
    (u : spaceFirstL2 T) :
    piolaSpatialProductOperator hT G D l u = piolaSpatialCoefficientOperator hT hG hD u := by
  rw [piolaSpatialProductOperator,piolaSlabProduct_eq_of_memLp (slabProductMemLp_of_bounded hG u),
    piolaSlabProduct_eq_of_memLp (slabProductMemLp_of_bounded hD u),
    slabProduct_eq_bounded hG,slabProduct_eq_bounded hD] <;> rfl

/-- Only positive-order coefficient derivatives require a spatial L² bound.
The constant part of the zeroth-order kinetic coefficient is allowed. -/
structure FinitePiolaSpatialCoefficients (T : ℝ) (n : ℕ)
    (A : List Space → SpaceTime → Space →L[ℝ] Space) : Prop where
  measurable : ∀ l, StronglyMeasurable (A l)
  smoothSlice : ∀ l t, t ∈ Ioo 0 T → ContDiff ℝ ∞ (fun x => A l (t,x))
  derivative : ∀ l e t, t ∈ Ioo 0 T → ∀ x,
    A (e::l) (t,x) = fderiv ℝ (fun y => A l (t,y)) x e
  bounded : ∀ l : List Space, l.length ≤ n-2 → MemLp (A l) ∞ (labelSlabMeasure T)
  spatialL2 : ∀ l : List Space, l ≠ [] → l.length ≤ n →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂timeMeasure T,
      MemLp (fun x => A l (t,x)) 2 (volume : Measure Space) ∧
      lpNorm (fun x => A l (t,x)) 2 volume ≤ M
  lipschitzBase : ∃ C : ℝ≥0,
    ∀ᵐ t ∂timeMeasure T, LipschitzWith C (fun x : Space => A [] (t,x))

private theorem FinitePiolaSpatialCoefficients.productMemLp {T : ℝ} {n : ℕ} (hn : 4 ≤ n)
    {A : List Space → SpaceTime → Space →L[ℝ] Space} (hA : FinitePiolaSpatialCoefficients T n A)
    {k : ℕ} (u : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo k u)
    {l p : List Space} (hSum : p.length+l.length ≤ k+1) (hTotal : p.length+l.length ≤ n) :
    slabProductMemLp (A p) (u l) := by
  by_cases hp : p.length ≤ n-2
  · exact slabProductMemLp_of_bounded (hA.bounded p hp) (u l)
  have hpN : p.length ≤ n := by omega
  have hne : p ≠ [] := by intro h; subst p; simp only [List.length_nil] at hp; omega
  obtain ⟨M,hM,hSlice⟩ := hA.spatialL2 p hne hpN
  exact slabProductMemLp_of_highCoefficient (hA.measurable p).aestronglyMeasurable
    hM hSlice u hu l (by omega)

private theorem FinitePiolaSpatialCoefficients.productWeakDerivative {T : ℝ} {n : ℕ} (hn : 4 ≤ n)
    {A : List Space → SpaceTime → Space →L[ℝ] Space} (hA : FinitePiolaSpatialCoefficients T n A)
    {k : ℕ} (u : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo k u)
    {l p : List Space} (hl : l.length < k) (hSum : p.length+l.length ≤ k)
    (hTotal : p.length+l.length < n) (e : Space) :
    IsSpatialWeakDerivative e (piolaSlabProduct (A p) (u l))
      (piolaSlabProduct (A p) (u (e::l))+piolaSlabProduct (A (e::p)) (u l)) := by
  have h₀ := hA.productMemLp hn u hu (l := l) (p := p) (by omega) (by omega)
  have h₁ := hA.productMemLp hn u hu (l := e::l) (p := p)
    (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
  have h₂ := hA.productMemLp hn u hu (l := l) (p := e::p)
    (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
  rw [piolaSlabProduct_eq_of_memLp h₀,piolaSlabProduct_eq_of_memLp h₁,piolaSlabProduct_eq_of_memLp h₂]
  exact isSpatialWeakDerivative_slabProduct (hA.smoothSlice p) (hA.derivative p e) (hu l e hl) h₀ h₁ h₂

set_option maxHeartbeats 14000000 in
/-- Spatial regularity of the same Piola solution under finite coefficient
bounds. Each commutator is the sum of the actual admissible products. -/
theorem exists_piolaJacobiDerivatives_of_finite_coefficients_to {T : ℝ} (hT : 0 < T)
    (U J B : SlabEndomorphism T) (g₀ g₁ : TimeL2 T SpatialL2)
    (n N : ℕ) (hN : 4 ≤ N) (hn : n ≤ N) (G D : List Space → SpaceTime → Space →L[ℝ] Space)
    (hG : FinitePiolaSpatialCoefficients T N G) (hD : FinitePiolaSpatialCoefficients T N D)
    (hGram : ActsAsSlabCoefficient (U.adjoint.comp U) (G []))
    (hDrift : ActsAsSlabCoefficient (U.adjoint.comp ((J.adjoint - J + B).comp U)) (D []))
    {κ : ℝ} (hκ : 0 < κ)
    (hCo : ∀ y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal,
      κ * ‖y‖^2 ≤ ⟪piolaJacobiOperator hT.le U J B y,y⟫)
    {y : TimeL2 T SpatialL2} (hy : y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal)
    (hEq : (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection (piolaJacobiOperator hT.le U J B y) =
      (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection (piolaJacobiSource hT.le U J g₀ g₁))
    (d : List Space → spaceFirstL2 T) (hd : HasSpatialWeakDerivativesTo n d)
    (hd₀ : d [] = slabSpatialSlices T (piolaJacobiSource hT.le U J g₀ g₁)) :
    let C := piolaSpatialProductOperator hT.le G D
    let W := slabSpatialPiolaSubspace hT
    ∃ u : List Space → spaceFirstL2 T, u [] = slabSpatialSlices T y ∧
      HasSpatialWeakDerivativesTo n u ∧ ∀ l : List Space, l.length ≤ n →
        let a := d l-spatialProductCommutator C u l
        u l ∈ W ∧ W.starProjection (C [] (u l)) = W.starProjection a ∧
          κ*‖u l‖ ≤ ‖W.starProjection a‖ := by
  intro C W
  let P := slabSpatialSlices T
  let V := meanZeroTimeSubspace hT.le PiolaSolenoidal
  let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
  have hG₀ := hG.bounded [] (Nat.zero_le _)
  have hD₀ := hD.bounded [] (Nat.zero_le _)
  let A₀ := piolaSpatialCoefficientOperator hT.le hG₀ hD₀
  have hZ (l : List Space) (hl : l.length ≤ 1) (w : spaceFirstL2 T) :
      C l w = piolaSpatialCoefficientOperator hT.le
        (hG.bounded l (by omega)) (hD.bounded l (by omega)) w :=
    piolaSpatialProductOperator_eq_bounded hT.le _ _ w
  let A₁ (e : Space) := piolaSpatialCoefficientOperator hT.le
    (hG.bounded [e] (by simp only [List.length_singleton]; omega))
    (hD.bounded [e] (by simp only [List.length_singleton]; omega))
  have h₁ (e : Space) (w : spaceFirstL2 T) : C [e] w = A₁ e w := hZ [e] le_rfl w
  have hBase (w : TimeL2 T SpatialL2) :
      A₀ (P w) = P (piolaJacobiOperator hT.le U J B w) :=
    slabSpatialSlices_piolaJacobiOperator_eq hT.le U J B hG₀ hD₀ hGram hDrift w
  have hY : P y ∈ W := (mem_slabSpatialPiolaSubspace hT (P y)).mpr (by
    rw [P.symm_apply_apply]; exact hy)
  have hCo' (w : spaceFirstL2 T) (hw : w ∈ W) : κ*‖w‖^2 ≤ ⟪A₀ w,w⟫ := by
    obtain ⟨v,rfl⟩ := P.surjective w
    have hv := (mem_slabSpatialPiolaSubspace hT (P v)).mp hw
    rw [P.symm_apply_apply] at hv
    rw [hBase,P.norm_map,P.inner_map_map]
    exact hCo v hv
  have hEq' : W.starProjection (A₀ (P y)) = W.starProjection (d []) := by
    rw [hBase,hd₀,← slabSpatialPiolaSubspace_starProjection hT,← slabSpatialPiolaSubspace_starProjection hT,hEq]
  have hDiff (e : Space) : ∃ M : ℝ, 0 ≤ M ∧
      (∀ h ∈ Ioc (0:ℝ) 1, ∀ w : spaceFirstL2 T,
        ‖spatialDifferenceCommutator e h A₀ w‖ ≤ M*‖w‖) ∧
      ∀ w : spaceFirstL2 T, Tendsto
        (fun k => spatialDifferenceCommutator e (differenceStep k) A₀ w) atTop (𝓝 (A₁ e w)) := by
    obtain ⟨CG,hLG⟩ := hG.lipschitzBase
    obtain ⟨CD,hLD⟩ := hD.lipschitzBase
    have hR (F : List Space → SpaceTime → Space →L[ℝ] Space)
        (hF : FinitePiolaSpatialCoefficients T N F) :
        ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂volume,
          F [e] (t,a) = fderiv ℝ (fun x : Space => F [] (t,x)) a e :=
      (ae_timeInterior T).mono fun t ht => Eventually.of_forall (hF.derivative [] e t ht)
    have h := piolaSpatialCoefficientOperator_commutator hT.le hG₀ hD₀
      (hG.measurable []) (hD.measurable []) (hG.measurable [e]) (hD.measurable [e])
      hLG hLD e (hR G hG) (hR D hD)
    obtain ⟨_,_,hm,hB,hL⟩ := h
    exact ⟨_,hm,hB,hL⟩
  have hProd (k : ℕ) (hk : k < n) (u : List Space → spaceFirstL2 T)
      (hu : HasSpatialWeakDerivativesTo k u) (e : Space) (l : List Space) (hl : l.length ≤ k)
      (p : List Space × List Space) (hp : p ∈ commutatorPartitions l) :
      IsSpatialWeakDerivative e (C p.1 (u p.2))
        (C (e::p.1) (u p.2)+C p.1 (u (e::p.2))) := by
    have hRight := commutatorPartitions_right_length hp
    have hSum := derivativePartitions_length (List.mem_filter.mp hp).1
    have hGProd := hG.productWeakDerivative hN u hu (hRight.trans_le hl) (hSum.symm ▸ hl)
      (hSum.symm ▸ hl.trans_lt (hk.trans_le hn)) e
    have hDProd := hD.productWeakDerivative hN u hu (hRight.trans_le hl) (hSum.symm ▸ hl)
      (hSum.symm ▸ hl.trans_lt (hk.trans_le hn)) e
    have h := hGProd.add (hDProd.compLpL (timeBackwardIntegral (E := Space) hT.le))
    simp only [C,piolaSpatialProductOperator]
    convert h using 1 <;> simp only [map_add] <;> abel
  have hOut := exists_fixedProjection_spatialWeakDerivatives_of_local_products
    n W (slabSpatialPiola_projection_translate hT) A₀ A₁ C h₁ hDiff hProd hκ hCo' d hd hY hEq'
  obtain ⟨u,hU₀,hu,hOut⟩ := hOut
  refine ⟨u,hU₀,hu,?_⟩
  intro l hl
  rw [hZ [] (by simp)]
  exact hOut l hl

/-- Use the coefficient bounds through the requested solution order. -/
theorem exists_piolaJacobiDerivatives_of_finite_coefficients {T : ℝ} (hT : 0 < T)
    (U J B : SlabEndomorphism T) (g₀ g₁ : TimeL2 T SpatialL2)
    (n : ℕ) (hn : 4 ≤ n) (G D : List Space → SpaceTime → Space →L[ℝ] Space)
    (hG : FinitePiolaSpatialCoefficients T n G) (hD : FinitePiolaSpatialCoefficients T n D)
    (hGram : ActsAsSlabCoefficient (U.adjoint.comp U) (G []))
    (hDrift : ActsAsSlabCoefficient (U.adjoint.comp ((J.adjoint - J + B).comp U)) (D []))
    {κ : ℝ} (hκ : 0 < κ)
    (hCo : ∀ y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal,
      κ * ‖y‖^2 ≤ ⟪piolaJacobiOperator hT.le U J B y,y⟫)
    {y : TimeL2 T SpatialL2} (hy : y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal)
    (hEq : (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection (piolaJacobiOperator hT.le U J B y) =
      (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection (piolaJacobiSource hT.le U J g₀ g₁))
    (d : List Space → spaceFirstL2 T) (hd : HasSpatialWeakDerivativesTo n d)
    (hd₀ : d [] = slabSpatialSlices T (piolaJacobiSource hT.le U J g₀ g₁)) :
    let C := piolaSpatialProductOperator hT.le G D
    let W := slabSpatialPiolaSubspace hT
    ∃ u : List Space → spaceFirstL2 T, u [] = slabSpatialSlices T y ∧
      HasSpatialWeakDerivativesTo n u ∧ ∀ l : List Space, l.length ≤ n →
        let a := d l-spatialProductCommutator C u l
        u l ∈ W ∧ W.starProjection (C [] (u l)) = W.starProjection a ∧
          κ*‖u l‖ ≤ ‖W.starProjection a‖ :=
  exists_piolaJacobiDerivatives_of_finite_coefficients_to hT U J B g₀ g₁ n n hn le_rfl
    G D hG hD hGram hDrift hκ hCo hy hEq d hd hd₀

/-- The differentiated product uses all Leibniz partitions of a word,
with its coefficients evaluated in the actual slab L² class. -/
def piolaOrderedProduct {T : ℝ} (A : List Space → SpaceTime → Space →L[ℝ] Space)
    (u : List Space → spaceFirstL2 T) (l : List Space) : spaceFirstL2 T :=
  ((derivativePartitions l).map (fun p => piolaSlabProduct (A p.1) (u p.2))).sum

@[simp] theorem piolaOrderedProduct_nil {T : ℝ}
    (A : List Space → SpaceTime → Space →L[ℝ] Space) (u : List Space → spaceFirstL2 T) :
    piolaOrderedProduct A u [] = piolaSlabProduct (A []) (u []) := by
  simp [piolaOrderedProduct,derivativePartitions]

theorem FinitePiolaSpatialCoefficients.orderedProduct_weakDerivatives_to {T : ℝ} {n m : ℕ}
    (hn : 4 ≤ n) (hm : m ≤ n) {A : List Space → SpaceTime → Space →L[ℝ] Space}
    (hA : FinitePiolaSpatialCoefficients T n A)
    (u : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo m u) :
    HasSpatialWeakDerivativesTo m (piolaOrderedProduct A u) := by
  intro l e hl
  let P (p : List Space × List Space) := piolaSlabProduct (A p.1) (u p.2)
  let Q (p : List Space × List Space) := piolaSlabProduct (A (e::p.1)) (u p.2)
  let R (p : List Space × List Space) := piolaSlabProduct (A p.1) (u (e::p.2))
  have hProduct (p : List Space × List Space) (hp : p ∈ derivativePartitions l) :
      IsSpatialWeakDerivative e (P p) (Q p+R p) := by
    have hLen := derivativePartitions_length hp
    have hRight : p.2.length < m := by omega
    have h := hA.productWeakDerivative hn u hu (l := p.2) (p := p.1) hRight (by omega) (by omega) e
    simpa only [P,Q,R,add_comm] using h
  have hSum (s : List (List Space × List Space)) (hs : ∀ p ∈ s, p ∈ derivativePartitions l) :
      IsSpatialWeakDerivative e (s.map P).sum (s.map (fun p => Q p+R p)).sum := by
    induction s with
    | nil =>
      intro φ
      simp
    | cons p s ih =>
      simpa only [List.map_cons,List.sum_cons] using
        (hProduct p (hs p List.mem_cons_self)).add (ih fun q hq => hs q (List.mem_cons_of_mem _ hq))
  have hNext : piolaOrderedProduct A u (e::l) =
      ((derivativePartitions l).map (fun p => Q p+R p)).sum := by
    unfold piolaOrderedProduct
    simp only [derivativePartitions,List.map_append,List.map_map,List.sum_append,Function.comp_def]
    change ((derivativePartitions l).map Q).sum+((derivativePartitions l).map R).sum = _
    rw [List.sum_map_add]
  rw [hNext]
  exact hSum (derivativePartitions l) (fun _ hp => hp)

theorem FinitePiolaSpatialCoefficients.orderedProduct_weakDerivatives {T : ℝ} {n : ℕ}
    (hn : 4 ≤ n) {A : List Space → SpaceTime → Space →L[ℝ] Space}
    (hA : FinitePiolaSpatialCoefficients T n A)
    (u : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo n u) :
    HasSpatialWeakDerivativesTo n (piolaOrderedProduct A u) :=
  hA.orderedProduct_weakDerivatives_to hn le_rfl u hu

theorem FinitePiolaSpatialCoefficients.product_slices_ae {T : ℝ} {n k : ℕ}
    (hn : 4 ≤ n) {A : List Space → SpaceTime → Space →L[ℝ] Space}
    (hA : FinitePiolaSpatialCoefficients T n A)
    (u : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo k u)
    (l p : List Space) (hk : p.length+l.length ≤ k+1) (hTotal : p.length+l.length ≤ n) :
    let V := (slabSpatialSlices T).symm
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, V (piolaSlabProduct (A p) (u l)) t x = A p (t,x) (V (u l) t x) := by
  have hMem := hA.productMemLp hn u hu hk hTotal
  rw [piolaSlabProduct_eq_of_memLp hMem]
  exact slabProduct_slices_ae _ _ hMem

end ChaplyginBlowup.Acoustic
