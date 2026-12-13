import ChaplyginBlowup.SlabOrderedSpatialCoefficients

/-! Measurable coefficient words and their actual spatial difference limits
from one derivative of each word. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 10000000 in
theorem exists_orderedSpatialSlabCoefficients_of_C1 {T : ℝ} (n : ℕ)
    {F : SpaceTime → Space →L[ℝ] Space}
    (hF : ∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F)
      (slabInterior T)) :
    let S : Set SpaceTime := slabInterior T
    let D (l : List Space) := orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
    (∀ l : List Space, l.length ≤ n → ∃ M : ℝ≥0, ∀ z ∈ S, ‖D l z‖ ≤ M) →
    (∀ l : List Space, l.length < n → ∃ M : ℝ≥0, ∀ z ∈ S,
      ‖(fderiv ℝ (D l) z).comp (inr ℝ ℝ Space)‖ ≤ M) →
    ∃ C : List Space → SpaceTime → Space →L[ℝ] Space,
      (∀ l, EqOn (C l) (D l) S) ∧
      (∀ l, StronglyMeasurable (C l)) ∧
      (∀ l : List Space, l.length ≤ n → MemLp (C l) ∞ (labelSlabMeasure T)) ∧
      ∀ l : List Space, l.length < n → ∀ e : Space, ∃ M : ℝ≥0,
        (∀ᵐ t ∂timeMeasure T, LipschitzWith M (fun a : Space => C l (t,a))) ∧
        ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
          C (e::l) (t,a) = fderiv ℝ (fun x : Space => C l (t,x)) a e := by
  classical
  intro S D hSize hSlope
  let C (l : List Space) := S.piecewise (D l) 0
  have hC (l : List Space) : EqOn (C l) (D l) S :=
    fun _ hz => piecewise_eq_of_mem _ _ _ hz
  have hOpen : IsOpen S := (slabInterior T).isOpen
  have hM (l : List Space) : StronglyMeasurable (C l) :=
    (hF l).continuousOn.measurable_piecewise
      continuousOn_const hOpen.measurableSet |>.stronglyMeasurable
  refine ⟨C,hC,hM,?_,?_⟩
  · intro l hl
    obtain ⟨M,hM₀⟩ := hSize l hl
    apply memLp_top_of_bound (hM l).aestronglyMeasurable (M:ℝ)
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ S
    · rw [hC l hz]
      exact hM₀ _ hz
    · simp only [C,piecewise_eq_of_notMem _ _ _ hz,Pi.zero_apply,norm_zero,NNReal.coe_nonneg]
  · intro l hl e
    obtain ⟨M,hM₁⟩ := hSlope l hl
    have hSlice (t : ℝ) (ht : t ∈ Ioo 0 T) (l : List Space) (a : Space) :
        C l (t,a) = D l (t,a) := hC l ⟨ht,mem_univ a⟩
    have hDer (t : ℝ) (ht : t ∈ Ioo 0 T) (a : Space) :
        HasFDerivAt (fun x => C l (t,x))
          ((fderiv ℝ (D l) (t,a)).comp (inr ℝ ℝ Space)) a := by
      rw [funext (hSlice t ht l)]
      have ha : (t,a) ∈ S := ⟨ht,mem_univ a⟩
      have hZ := ((hF l).contDiffAt (hOpen.mem_nhds ha)).differentiableAt one_ne_zero
      exact hZ.hasFDerivAt.comp a (hasFDerivAt_prodMk_right t a)
    refine ⟨M,?_,?_⟩
    · filter_upwards [ae_timeInterior T] with t ht
      apply lipschitzWith_of_nnnorm_fderiv_le (fun a => (hDer t ht a).differentiableAt)
      intro a
      change ‖fderiv ℝ (fun x => C l (t,x)) a‖ ≤ M
      rw [(hDer t ht a).fderiv]
      exact hM₁ _ ⟨ht,mem_univ a⟩
    · filter_upwards [ae_timeInterior T] with t ht
      apply Eventually.of_forall
      intro a
      rw [(hDer t ht a).fderiv,hSlice t ht (e::l) a,comp_apply,inr_apply]
      rfl

end ChaplyginBlowup.Acoustic
