import ChaplyginBlowup.SlabOperatorCalculus
import ChaplyginBlowup.LagrangianFlow

/-! Actual smooth pointwise coefficients induce differentiable spatial operators. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 950000 in
theorem exists_spatialOperators_from_smooth_field {T C D K : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    {O : Set SpaceTime} (hO : IsOpen O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {A : SpaceTime → E →L[ℝ] F} (hA : ContDiffOn ℝ ∞ A O)
    (hAb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖A z‖ ≤ C)
    (hDb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional (1, 0) A z‖ ≤ D)
    (hKb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space),
      ‖directional (1, 0) (directional (1, 0) A) z‖ ≤ K) :
    let F₁ := Lp E 2 (volume : Measure Space)
    let F₂ := Lp F 2 (volume : Measure Space)
    ∃ P Q : ℝ → F₁ →L[ℝ] F₂,
      ContinuousOn P (Icc 0 T) ∧ ContinuousOn Q (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt P (Q t) t) ∧
      (∀ t ∈ Icc 0 T, ‖P t‖ ≤ C ∧ ‖Q t‖ ≤ D) ∧
      ∀ t ∈ Icc 0 T, ∀ f : F₁, ∀ᵐ a ∂(volume : Measure Space),
        P t f a = A (t, a) (f a) ∧ Q t f a = directional (1, 0) A (t, a) (f a) := by
  intro F₁ F₂
  let B := directional (1, 0) A
  have hB := directional_contDiffOn hO (1, 0) hA
  have hAt (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun a : Space => A (t, a)) volume := by
    have h₁ : Continuous (fun a : Space => A (t, a)) := continuousOn_univ.mp
      (hA.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun a _ => hSlab ⟨ht, mem_univ a⟩))
    exact h₁.aestronglyMeasurable
  have hBt (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun a : Space => B (t, a)) volume := by
    have h₁ : Continuous (fun a : Space => B (t, a)) := continuousOn_univ.mp
      (hB.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun a _ => hSlab ⟨ht, mem_univ a⟩))
    exact h₁.aestronglyMeasurable
  have hDer (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) : HasDerivAt (fun s => A (s, a)) (B (t, a)) t :=
    hasDerivAt_timeSlice (z := (t, a))
      ((hA.contDiffAt (hO.mem_nhds (hSlab ⟨ht, mem_univ a⟩))).differentiableAt (by simp))
  let L : ℝ≥0 := ⟨K, hK⟩
  have hLip (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 T) (a : Space) :
      ‖B (t, a) - B (s, a)‖ ≤ L * ‖t - s‖ := by
    have hTime (r : ℝ) (hr : r ∈ Icc 0 T) :
        HasDerivAt (fun x => B (x, a)) (directional (1, 0) B (r, a)) r :=
      hasDerivAt_timeSlice (z := (r, a))
        ((hB.contDiffAt (hO.mem_nhds (hSlab ⟨hr, mem_univ a⟩))).differentiableAt (by simp))
    exact (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hTime r hr).hasDerivWithinAt) (fun r hr => hKb (r, a) ⟨hr, mem_univ a⟩) hs ht
  exact exists_spatialOperators_of_uniform_derivative (μ := (volume : Measure Space)) hC hD
    (fun t a => A (t, a)) (fun t a => B (t, a)) hAt hBt
    (fun t ht a => hAb (t, a) ⟨ht, mem_univ a⟩) (fun t ht a => hDb (t, a) ⟨ht, mem_univ a⟩)
    hDer hLip

end ChaplyginBlowup.Acoustic
