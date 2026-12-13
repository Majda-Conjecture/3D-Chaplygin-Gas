import ChaplyginBlowup.TransverseFrameDerivativesOfFlow

/-! Lifting a true spatial flow to the label-angle domain preserves its
Fréchet bound and gives exactly the original perpendicular frame. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 9600000 in
theorem norm_iteratedFDerivWithin_labelAngleLift_le {U : Set Space} (hU : IsOpen U)
    (X : Space → F) (hX : ContDiffOn ℝ ∞ X U) :
    let O : Set (Space × ℝ) := Prod.fst ⁻¹' U
    let X₀ (x : Space × ℝ) := X x.1
    ContDiffOn ℝ ∞ X₀ O ∧ ∀ x ∈ O, ∀ m,
      ‖iteratedFDerivWithin ℝ m X₀ O x‖ ≤ ‖iteratedFDerivWithin ℝ m X U x.1‖ := by
  intro O X₀
  let π := ContinuousLinearMap.fst ℝ Space ℝ
  have hO : IsOpen O := hU.preimage π.continuous
  have hs : ContDiffOn ℝ ∞ X₀ O := hX.comp π.contDiff.contDiffOn (fun _ hx => hx)
  refine ⟨hs,fun x hx m => ?_⟩
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  change ‖iteratedFDerivWithin ℝ m (X ∘ π) (π ⁻¹' U) x‖ ≤ ‖iteratedFDerivWithin ℝ m X U (π x)‖
  rw [π.iteratedFDerivWithin_comp_right hX hU.uniqueDiffOn hO.uniqueDiffOn hx hm]
  have hπ : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    exact norm_fst_le z
  have hp : (∏ _i : Fin m, ‖π‖) ≤ 1 := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using (pow_le_one₀ (norm_nonneg π) hπ : ‖π‖^m ≤ 1)
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hp)

theorem transverseFrame_differential_labelAngleLift_eq (X : Space → F) (R : E →L[ℝ] Space)
    {x : Space × ℝ} (hX : DifferentiableAt ℝ X x.1) :
    (fderiv ℝ (fun y : Space × ℝ => X y.1) x).comp ((inl ℝ Space ℝ).comp R) =
      (fderiv ℝ X x.1).comp R := by
  let π := ContinuousLinearMap.fst ℝ Space ℝ
  have hD : HasFDerivAt (fun y : Space × ℝ => X y.1) ((fderiv ℝ X x.1).comp π) x :=
    hX.hasFDerivAt.comp x π.hasFDerivAt
  rw [hD.fderiv]
  rfl

end ChaplyginBlowup.Ray
