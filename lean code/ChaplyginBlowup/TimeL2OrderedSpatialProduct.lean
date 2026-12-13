import ChaplyginBlowup.OrderedJetProduct
import ChaplyginBlowup.TimeSobolevSpace
import Mathlib.Order.Filter.Finite

/-! Lift the ordered weak Leibniz rule to the actual L² time slices.
At a fixed derivative word only the finitely many Leibniz terms need
a common almost-everywhere set. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

/-- All the listed derivatives are represented in the actual time L² space. -/
def HasTimeL2SpatialWeakDerivativesTo {T : ℝ} (N : ℕ) (U : List Space → TimeL2 T L²) : Prop :=
  ∀ l e, l.length < N → ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (U l t) (U (e::l) t)

omit [CompleteSpace K] in
theorem HasTimeL2SpatialWeakDerivativesTo.mono {T : ℝ} {M N : ℕ} {U : List Space → TimeL2 T L²}
    (hU : HasTimeL2SpatialWeakDerivativesTo N U) (hMN : M ≤ N) :
    HasTimeL2SpatialWeakDerivativesTo M U :=
  fun l e hl => hU l e (hl.trans_le hMN)

omit [CompleteSpace K] in
theorem HasTimeL2SpatialWeakDerivativesTo.coordinateSlices {T : ℝ} {N : ℕ}
    {U : List Space → TimeL2 T L²} (hU : HasTimeL2SpatialWeakDerivativesTo N U) :
    ∀ᵐ t ∂timeMeasure T, ∀ (l : List (Fin 3)), l.length < N → ∀ i,
      IsSpatialWeakDerivative (axis i) (U (l.map axis) t) (U ((i::l).map axis) t) := by
  have hOne (l : List (Fin 3)) (i : Fin 3) :
      ∀ᵐ t ∂timeMeasure T, l.length < N →
        IsSpatialWeakDerivative (axis i) (U (l.map axis) t) (U ((i::l).map axis) t) := by
    by_cases hl : l.length < N
    · exact (hU (l.map axis) (axis i) (by simpa only [List.length_map] using hl)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hl h).elim
  filter_upwards [ae_all_iff.mpr (fun l => ae_all_iff.mpr (hOne l))] with t ht
  exact fun l hl i => ht l i hl

omit [CompleteSpace K] in
theorem HasTimeL2SpatialWeakDerivativesTo.add {T : ℝ} {N : ℕ} {U V : List Space → TimeL2 T L²}
    (hU : HasTimeL2SpatialWeakDerivativesTo N U) (hV : HasTimeL2SpatialWeakDerivativesTo N V) :
    HasTimeL2SpatialWeakDerivativesTo N (U+V) := by
  intro l e hl
  filter_upwards [hU l e hl,hV l e hl,Lp.coeFn_add (U l) (V l),Lp.coeFn_add (U (e::l)) (V (e::l))]
    with t hu hv h₁ h₂
  change IsSpatialWeakDerivative e ((U l+V l) t) ((U (e::l)+V (e::l)) t)
  rw [show (U l+V l) t = U l t+V l t from h₁,show (U (e::l)+V (e::l)) t = U (e::l) t+V (e::l) t from h₂]
  exact hu.add hv

omit [CompleteSpace K] in
theorem HasTimeL2SpatialWeakDerivativesTo.sub {T : ℝ} {N : ℕ} {U V : List Space → TimeL2 T L²}
    (hU : HasTimeL2SpatialWeakDerivativesTo N U) (hV : HasTimeL2SpatialWeakDerivativesTo N V) :
    HasTimeL2SpatialWeakDerivativesTo N (U-V) := by
  intro l e hl
  filter_upwards [hU l e hl,hV l e hl,Lp.coeFn_sub (U l) (V l),Lp.coeFn_sub (U (e::l)) (V (e::l))]
    with t hu hv h₁ h₂
  change IsSpatialWeakDerivative e ((U l-V l) t) ((U (e::l)-V (e::l)) t)
  rw [show (U l-V l) t = U l t-V l t from h₁,show (U (e::l)-V (e::l)) t = U (e::l) t-V (e::l) t from h₂]
  exact hu.sub hv

omit [CompleteSpace K] in
theorem HasTimeL2SpatialWeakDerivativesTo.finsetSum {T : ℝ} {N : ℕ} {ι : Type*}
    (s : Finset ι) (U : ι → List Space → TimeL2 T L²)
    (hU : ∀ i ∈ s, HasTimeL2SpatialWeakDerivativesTo N (U i)) :
    HasTimeL2SpatialWeakDerivativesTo N (fun l => ∑ i ∈ s,U i l) := by
  intro l e hl
  filter_upwards [s.eventually_all.mpr (fun i hi => hU i hi l e hl),
    Lp.coeFn_fun_finsetSum s (fun i => U i l),Lp.coeFn_fun_finsetSum s (fun i => U i (e::l))]
    with t hd h₁ h₂
  rw [show (∑ i ∈ s,U i l) t = ∑ i ∈ s,U i l t from h₁,
    show (∑ i ∈ s,U i (e::l)) t = ∑ i ∈ s,U i (e::l) t from h₂]
  intro φ
  rw [sum_inner,sum_inner,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => hd i hi φ

omit [CompleteSpace K] in
theorem HasTimeL2SpatialWeakDerivativesTo.map {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ} {N : ℕ} {U : List Space → TimeL2 T L²}
    (hU : HasTimeL2SpatialWeakDerivativesTo N U) (M : L² →L[ℝ] HilbertSpatialL2 E)
    (hM : ∀ e : Space, ∀ {u v}, IsSpatialWeakDerivative e u v → IsSpatialWeakDerivative e (M u) (M v)) :
    HasTimeL2SpatialWeakDerivativesTo N (fun l => M.compLpL 2 (timeMeasure T) (U l)) := by
  intro l e hl
  filter_upwards [hU l e hl,M.coeFn_compLpL (U l),M.coeFn_compLpL (U (e::l))] with t hd h₁ h₂
  change IsSpatialWeakDerivative e ((M.compLpL 2 (timeMeasure T) (U l)) t)
    ((M.compLpL 2 (timeMeasure T) (U (e::l))) t)
  rw [h₁,h₂]
  exact hM e hd

/-- Integrate the two-endpoint product estimate while retaining the
single high norm in each term. -/
theorem norm_timeL2_le_of_tame_timeSlices {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (d : TimeL2 T E) (u₀ u₁ : TimeL2 T ℝ) {K A₀ A₁ : ℝ}
    (hK : 0 ≤ K) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (h₀ : ∀ᵐ t ∂timeMeasure T, 0 ≤ u₀ t) (h₁ : ∀ᵐ t ∂timeMeasure T, 0 ≤ u₁ t)
    (h : ∀ᵐ t ∂timeMeasure T, ‖d t‖ ≤ K*max (A₁*u₀ t) (A₀*u₁ t)) :
    ‖d‖ ≤ K*(A₁*‖u₀‖+A₀*‖u₁‖) := by
  let g : TimeL2 T ℝ := A₁ • u₀+A₀ • u₁
  have hDom : ∀ᵐ t ∂timeMeasure T, ‖d t‖ ≤ K*‖g t‖ := by
    filter_upwards [h,h₀,h₁,Lp.coeFn_add (A₁ • u₀) (A₀ • u₁),
      Lp.coeFn_smul A₁ u₀,Lp.coeFn_smul A₀ u₁] with t ht h₀t h₁t hAdd hmul₀ hmul₁
    have hg : g t = A₁*u₀ t+A₀*u₁ t := by
      change (A₁ • u₀+A₀ • u₁) t = _
      rw [hAdd]
      change (A₁ • u₀) t+(A₀ • u₁) t = _
      rw [hmul₀,hmul₁]
      rfl
    have hP := mul_nonneg hA₁ h₀t
    have hQ := mul_nonneg hA₀ h₁t
    rw [hg,Real.norm_of_nonneg (add_nonneg hP hQ)]
    exact ht.trans (mul_le_mul_of_nonneg_left (max_le
      (le_add_of_nonneg_right hQ) (le_add_of_nonneg_left hP)) hK)
  refine (Lp.norm_le_mul_norm_of_ae_le_mul hDom).trans (mul_le_mul_of_nonneg_left ?_ hK)
  simpa only [g,norm_smul,Real.norm_of_nonneg hA₀,Real.norm_of_nonneg hA₁] using
    norm_add_le (A₁ • u₀) (A₀ • u₁)

omit [CompleteSpace K] in
set_option maxHeartbeats 11000000 in
theorem exists_timeL2_orderedSpatialProduct {T : ℝ} (N : ℕ)
    (A : ℝ → List Space → L² →L[ℝ] L²)
    (M : List Space → TimeL2 T L² →L[ℝ] TimeL2 T L²)
    (hM : ∀ l (u : TimeL2 T L²), ∀ᵐ t ∂timeMeasure T, M l u t = A t l (u t))
    (hA : ∀ t ∈ Icc 0 T, ∀ l e, ∀ {u v}, IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (A t l u) (A t (e::l) u+A t l v))
    (U : List Space → TimeL2 T L²) (hU : HasTimeL2SpatialWeakDerivativesTo N U) :
    ∃ V : List Space → TimeL2 T L²,
      V [] = M [] (U []) ∧
      (∀ l, ∀ᵐ t ∂timeMeasure T, V l t = orderedJetProduct (A t) (fun j => U j t) l) ∧
      HasTimeL2SpatialWeakDerivativesTo N V := by
  classical
  let μ := timeMeasure T
  let P (z : List Space × List Space) := M z.1 (U z.2)
  let V (l : List Space) := ((derivativePartitions l).map P).sum
  have hP (p : List Space × List Space) : ∀ᵐ t ∂μ, P p t = A t p.1 (U p.2 t) :=
    hM p.1 (U p.2)
  have hS (l : List (List Space × List Space)) :
      ∀ᵐ t ∂μ, (l.map P).sum t = (l.map (fun p => A t p.1 (U p.2 t))).sum := by
    induction l with
    | nil =>
      simp only [List.map_nil,List.sum_nil]
      exact (Lp.coeFn_zero L² 2 μ).mono fun t ht => by simpa only [Pi.zero_apply] using ht
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons]
      filter_upwards [Lp.coeFn_add (P p) (l.map P).sum,hP p,ih] with t h₁ h₂ h₃
      rw [show (P p+(l.map P).sum) t = P p t+(l.map P).sum t from h₁,h₂,h₃]
  have hSlice (l : List Space) : ∀ᵐ t ∂μ, V l t = orderedJetProduct (A t) (fun j => U j t) l :=
    hS (derivativePartitions l)
  refine ⟨V,by simp [V,derivativePartitions,P],hSlice,?_⟩
  intro l e hl
  let I := (derivativePartitions l).toFinset
  have hUFinite : ∀ᵐ t ∂μ, ∀ p ∈ I, IsSpatialWeakDerivative e (U p.2 t) (U (e::p.2) t) := by
    apply I.eventually_all.mpr
    intro p hp
    have hmem : p ∈ derivativePartitions l := List.mem_toFinset.mp hp
    have hlen := derivativePartitions_length hmem
    exact hU p.2 e (by omega)
  filter_upwards [hSlice l,hSlice (e::l),hUFinite,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t h₁ h₂ h₃ ht
  rw [h₁,h₂]
  apply orderedJetProduct_weakDerivative (A t) (fun j => U j t) l e e
  intro p hp
  exact hA t (Ioc_subset_Icc_self ht) p.1 e (h₃ p (List.mem_toFinset.mpr hp))

end ChaplyginBlowup
