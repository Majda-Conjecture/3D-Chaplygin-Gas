import ChaplyginBlowup.AcousticWeightedPressureReadout
import ChaplyginBlowup.WeightedAcousticSymmetricSource

/-! Differentiate the very same raw pressure source in kinetic
variables. The term with all derivatives on the sound field is
separated from the coefficient commutator before projection. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup

open TimeSobolev

theorem HasTimeL2SpatialWeakDerivativesTo.eq_of_base
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {m n : ℕ} {U V : List Space → TimeL2 T (HilbertSpatialL2 E)}
    (hU : HasTimeL2SpatialWeakDerivativesTo m U) (hV : HasTimeL2SpatialWeakDerivativesTo n V)
    (h₀ : U [] = V []) (l : List Space) (hm : l.length ≤ m) (hn : l.length ≤ n) : U l = V l := by
  induction l with
  | nil => exact h₀
  | cons e l ih =>
    have hm' : l.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hm
    have hn' : l.length < n := by simpa only [List.length_cons,Nat.succ_le_iff] using hn
    have he := ih hm'.le hn'.le
    apply Lp.ext
    filter_upwards [hU l e hm',hV l e hn'] with t hu hv
    rw [he] at hu
    exact hu.unique hv

namespace Acoustic

open Helmholtz Variational

def weightedKineticPressureFeedback (a R : ℝ) (c : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) : AcousticFibre →L[ℝ] AcousticFibre :=
  (energyPairMap.comp (inr ℝ ℝ Space)).comp
    ((weightedPressureOperator a R c v z).comp
      ((WithLp.fstL 2 ℝ ℝ Space).prod (WithLp.sndL 2 ℝ ℝ Space)))

@[simp] theorem weightedKineticPressureFeedback_snd (a R : ℝ) (c : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) (w : AcousticFibre) :
    (weightedKineticPressureFeedback a R c v z w).snd =
      weightedPressureOperator a R c v z (w.fst,w.snd) := rfl

/-- The fixed weight term is estimated with bounded derivatives.
Every term in the remaining operator has a decaying physical factor. -/
theorem weightedPressureOperator_sub_static_apply (a R : ℝ) (c : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) (p : ℝ) (q : Space) :
    let g := conjugatingLogGradient a R z.2
    weightedPressureOperator a R c v z (p,q)-
        weightedPressureOperator a R (fun _ => 1) (fun _ => 0) z (p,q) =
      ⟪v z,g⟫ • q-velocitySkew v z q-((c z^3-1)*p) • g := by
  intro g
  have hZero : velocitySkew (fun _ : SpaceTime => (0:Space)) z = 0 := by
    simp [velocitySkew,velocityJacobian]
  simp [weightedPressureOperator_apply,conjugatingPressureSource,hZero,sub_mul,sub_smul,g] <;> abel

set_option maxHeartbeats 8400000 in
theorem AcousticPressureSpatialData.raw_base_eq_of_symmetric {T κ a R : ℝ}
    {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {B : Variables ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hQ : ∀ t, MemLp (fun x => weightedSymmetricAcousticFeedback a R c v (t,x))
      ∞ (volume : Measure Space))
    (hK : MemLp (fun t : ℝ => spatialCoefficientL2 (hQ t)) ∞ (timeMeasure T))
    (X W V : TimeL2 T EnergySpace)
    (Y : AcousticPressureSpatialData T n κ ρ hρ H B
      (slabSpatialSlices T (acousticVectorL2.compLpL 2 (timeMeasure T) (X+boundedL2Multiplier hK W))))
    (hW : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      W t x = energyPairMap (c (t,x)^2*(V t x).fst,(V t x).snd)) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (Y.raw []) t x =
        (X t x).snd+weightedPressureOperator a R c v (t,x) ((V t x).fst,(V t x).snd) := by
  let τ := timeMeasure T
  let K (t : ℝ) := spatialCoefficientL2 (hQ t)
  let J := boundedL2Multiplier hK W
  let D : TimeL2 T EnergySpace := X+J
  let L := acousticVectorL2.compLpL 2 τ
  have hBase : (slabSpatialSlices T).symm (Y.raw []) = L D := by
    rw [Y.raw_base]
    exact (slabSpatialSlices T).symm_apply_apply _
  rw [hBase]
  filter_upwards [hW,acousticVectorL2.coeFn_compLpL D,Lp.coeFn_add X J,boundedL2Multiplier_ae hK W]
    with t ht hLt hDt hJt
  change L D t = acousticVectorL2 (D t) at hLt
  change D t = X t+J t at hDt
  change J t = K t (W t) at hJt
  rw [hLt,hDt,hJt]
  filter_upwards [ht,acousticVectorL2_ae (X t+K t (W t)),Lp.coeFn_add (X t) (K t (W t)),
    spatialCoefficientL2_ae (hQ t) (W t)] with x hx hLx hs hKx
  have hS : (X t+K t (W t)) x = X t x+K t (W t) x := hs
  change K t (W t) x = weightedSymmetricAcousticFeedback a R c v (t,x) (W t x) at hKx
  rw [hLx,hS,hKx,hx,weightedSymmetricAcousticFeedback_apply] <;> rfl

set_option maxHeartbeats 18500000 in
theorem AcousticPressureSpatialData.raw_leibniz_in_kineticVariables {T κ a R : ℝ}
    (hT : 0 < T) {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {B : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ H B F)
    {c γ : SpaceTime → ℝ} {v u f : SpaceTime → Space}
    (X U : List Space → TimeL2 T EnergySpace)
    (hX : HasTimeL2SpatialWeakDerivativesTo n X) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hX₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (X [] t x).snd = weightedPressureBase a R v u f γ (t,x)) :
    let τ := timeMeasure T
    let I := Icc (0:ℝ) T
    let Z (l : List Space) := (slabSpatialSlices T).symm (Y.raw l)
    let P := weightedPressureBase a R v u f γ
    let Q (t : I) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z [] t x =
      P (t,x)+weightedPressureOperator a R c v (t,x) ((U [] t x).fst,(U [] t x).snd)) →
    ∀ (hQ : ∀ t, ContDiff ℝ ∞ (Q t)) (b : List Space → ℝ) (L : List Space → ℝ≥0),
    ∀ (hb : ∀ t l x, ‖orderedDerivative l (Q t) x‖ ≤ b l),
    (∀ l t s x, ‖orderedDerivative l (Q t) x-orderedDerivative l (Q s) x‖ ≤ L l*dist t s) →
    ∀ l : List Space, l.length ≤ n →
      ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        let A := spatialOrderedMultiplier (hQ s) b (hb s)
        Z l t = acousticVectorL2 (X l t)+acousticVectorL2 (A [] (U l t))+
          acousticVectorL2 (spatialWeakCommutator A (fun j => U j t) l) := by
  intro τ I Z P Q hRaw hQ b L hb hL
  obtain ⟨D,hD,hSlices,hBase⟩ := exists_timeL2_spatialJets_of_localMultiplier hT.le n Q hQ b L hb hL U hU
  let K (l : List Space) := acousticVectorL2.compLpL 2 τ ((X+D) l)
  have hK : HasTimeL2SpatialWeakDerivativesTo n K :=
    (hX.add hD).map acousticVectorL2 (fun _ _ _ h => h.compLpL (WithLp.sndL 2 ℝ ℝ Space))
  have hZ : HasTimeL2SpatialWeakDerivativesTo n Z := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [Z,LinearIsometryEquiv.apply_symm_apply] using Y.raw_spatial l e hl
  have hK₀ : Z [] = K [] := by
    have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
    apply Lp.ext
    filter_upwards [hRaw,hBase,hX₀,acousticVectorL2.coeFn_compLpL ((X+D) []),
      Lp.coeFn_add (X []) (D []),hTime] with t hz hd hx hkt hs ht
    let s : I := ⟨t,Ioc_subset_Icc_self ht⟩
    have hst : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    change K [] t = acousticVectorL2 ((X+D) [] t) at hkt
    rw [hkt]
    change (X []+D []) t = X [] t+D [] t at hs
    change Z [] t = acousticVectorL2 ((X []+D []) t)
    rw [hs,map_add]
    apply Lp.ext
    filter_upwards [hz,hx,hd,acousticVectorL2_ae (X [] t),acousticVectorL2_ae (D [] t),
      Lp.coeFn_add (acousticVectorL2 (X [] t)) (acousticVectorL2 (D [] t))] with x hz' hx' hd' hX' hD' hSum
    rw [hSum,Pi.add_apply,hX',hD']
    change Z [] t x = (X [] t x).snd+(D [] t x).snd
    change D [] t x = Q (projIcc 0 T hT.le t) x (U [] t x) at hd'
    rw [hz',hx',hd',hst,weightedKineticPressureFeedback_snd] <;> rfl
  intro l hl
  rw [hZ.eq_of_base hK hK₀ l hl hl]
  filter_upwards [hSlices l,acousticVectorL2.coeFn_compLpL ((X+D) l),Lp.coeFn_add (X l) (D l)]
    with t hDt ht hs
  change K l t = acousticVectorL2 ((X+D) l t) at ht
  change (X l+D l) t = X l t+D l t at hs
  let A := spatialOrderedMultiplier (hQ (projIcc 0 T hT.le t)) b (hb (projIcc 0 T hT.le t))
  change D l t = spatialWeakOrderedProduct A (fun j => U j t) l at hDt
  change K l t = _
  rw [ht,show (X+D) l t = X l t+D l t from hs,map_add,hDt,spatialWeakOrderedProduct_eq,map_add]
  abel

end Acoustic

end ChaplyginBlowup
