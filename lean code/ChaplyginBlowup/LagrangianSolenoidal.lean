import ChaplyginBlowup.TimeJacobiVariational
import ChaplyginBlowup.TestSobolev

/-! Use the Helmholtz projection to express the Lagrangian divergence constraint as a closed kernel in a time Sobolev space.
Test the weak spatial divergence against gradients of smooth compactly supported functions. -/

noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

private theorem inner_testGradient (H : Fields volume) (φ : ScalarTest) :
    ⟪H,testGradient volume φ⟫ = ∫ x, ⟪H x,gradient φ x⟫ := by
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae ((testGradient_ae volume φ).mono fun x hx =>
    congrArg (fun y : Space => ⟪H x,y⟫) hx)

theorem projection_eq_zero_iff_weak_divergence (H : Fields volume) :
    projection volume H = 0 ↔
      ∀ φ : ScalarTest, (∫ x, ⟪H x,gradient φ x⟫) = 0 := by
  change (gradientSpace volume).starProjection H = 0 ↔ _
  rw [Submodule.starProjection_apply_eq_zero_iff]
  constructor
  · intro h φ
    rw [← inner_testGradient]
    have hg : testGradient volume φ ∈ gradientSpace volume := by
      apply (Submodule.span ℝ (testGradients volume)).le_topologicalClosure
      apply Submodule.subset_span
      rw [testGradients_eq_range]
      exact ⟨φ,rfl⟩
    exact Submodule.inner_left_of_mem_orthogonal hg h
  · intro h
    have hle : gradientSpace volume ≤ (ℝ ∙ H)ᗮ := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rw [testGradients_eq_range]
        rintro _ ⟨φ,rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          ((inner_testGradient H φ).trans (h φ))
      · exact Submodule.isClosed_orthogonal _
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro g hg
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hg)

end ChaplyginBlowup.Helmholtz

namespace ChaplyginBlowup.TimeSobolev

open ChaplyginBlowup.Helmholtz in
/-- For the Piola-transformed field, apply the actual spatial gradient
projection on almost every time slice. -/
def solenoidalConstraint (T : ℝ)
    (pull : TimeL2 T (Fields volume) →L[ℝ] TimeL2 T (Fields volume)) :
    TimeL2 T (Fields volume) →L[ℝ] TimeL2 T (Fields volume) :=
  ((projection volume).compLpL 2 (timeMeasure T)).comp pull

open ChaplyginBlowup.Helmholtz in
theorem solenoidalConstraint_eq_zero_iff {T : ℝ}
    (pull : TimeL2 T (Fields volume) →L[ℝ] TimeL2 T (Fields volume))
    (u : TimeL2 T (Fields volume)) :
    solenoidalConstraint T pull u = 0 ↔ ∀ᵐ t ∂timeMeasure T,
      ∀ φ : ScalarTest, (∫ x, ⟪pull u t x,gradient φ x⟫) = 0 := by
  change (projection volume).compLpL 2 (timeMeasure T) (pull u) = 0 ↔ _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have he := (projection volume).coeFn_compLpL (pull u)
  constructor
  · intro h
    filter_upwards [h,he] with t ht hp
    exact (projection_eq_zero_iff_weak_divergence _).mp (hp.symm.trans ht)
  · intro h
    filter_upwards [h,he] with t ht hp
    exact hp.trans ((projection_eq_zero_iff_weak_divergence _).mpr ht)

open ChaplyginBlowup.Helmholtz in
set_option maxHeartbeats 900000 in
theorem mem_solenoidalH10_iff {T : ℝ}
    (pull : TimeL2 T (Fields volume) →L[ℝ] TimeL2 T (Fields volume))
    (u : Graph T (Fields volume)) :
    u ∈ constrainedH10 (solenoidalConstraint T pull) ↔ u ∈ H10 T ∧
      ∀ᵐ t ∂timeMeasure T, ∀ φ : ScalarTest, (∫ x, ⟪pull u.fst t x,gradient φ x⟫) = 0 :=
  (mem_constrainedH10 (solenoidalConstraint T pull) u).trans
    (and_congr Iff.rfl (solenoidalConstraint_eq_zero_iff pull u.fst))

end ChaplyginBlowup.TimeSobolev
