import ChaplyginBlowup.SeedGevreySpatialLinear
import ChaplyginBlowup.SeedGevreySpatialSupProducts
import ChaplyginBlowup.SeedSoundDivergenceGevrey

/-! The three velocity products in the actual second transverse force.
Both velocity factors retain their first Mach power. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
local notation "Op" => (Space →L[ℝ] Space)

theorem transverse_skewJacobian_grade {J : Space → Op} {u : Space → Space}
    (hJ : ContDiff ℝ ∞ J) (hu : ContDiff ℝ ∞ u) {A B R μ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hμ : 0 ≤ μ)
    (hJG : SpatialGevreySup J (A*μ) R) (huG : SpatialGevreyL2 u (B*μ) R) :
    let adj : Op →L[ℝ] Op := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
    let skew := ContinuousLinearMap.id ℝ Op-adj
    SpatialGevreyL2 (fun x => (J x-(J x).adjoint) (u x))
      ((‖ContinuousLinearMap.id ℝ Op‖*‖skew‖*A*B)*μ^2) (2*R) := by
  intro adj skew
  have h := SpatialGevreyL2.bilinear (ContinuousLinearMap.id ℝ Op)
    (skew.contDiff.comp hJ) hu (mul_nonneg (norm_nonneg skew) (mul_nonneg hA hμ)) (mul_nonneg hB hμ) hR
    (hJG.postcomp hJ skew) huG
  rw [show (‖ContinuousLinearMap.id ℝ Op‖*‖skew‖*A*B)*μ^2 = ‖ContinuousLinearMap.id ℝ Op‖*(‖skew‖*(A*μ))*(B*μ) by ring]
  exact h

theorem transverse_selfAdvection_grade {a : Space → Space} (ha : ContDiff ℝ ∞ a)
    {A B R μ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hμ : 0 ≤ μ)
    (haS : SpatialGevreySup a (A*μ) R) (haG : SpatialGevreyL2 a (B*μ) R) :
    SpatialGevreyL2 (fun x => fderiv ℝ a x (a x))
      ((‖ContinuousLinearMap.id ℝ Op‖*(12*R*A)*B)*μ^2) (2*(4*R)) := by
  have h := SpatialGevreyL2.bilinear (ContinuousLinearMap.id ℝ Op)
    (ha.fderiv_right (m := ∞) (by simp)) ha (by positivity) (mul_nonneg hB hμ) (by positivity)
    (haS.of_fderiv ha (mul_nonneg hA hμ) hR)
    (spatialGevreyL2_mono (mul_nonneg hB hμ) hR le_rfl (show R ≤ 4*R by linarith) haG)
  rw [show (‖ContinuousLinearMap.id ℝ Op‖*(12*R*A)*B)*μ^2 = ‖ContinuousLinearMap.id ℝ Op‖*(12*R*(A*μ))*(B*μ) by ring]
  exact h

/-- Both the mean velocity and the parallel incoming velocity occur in this
form. The same estimate applies separately to each one. -/
theorem transverse_fastVelocity_grade {m a u : Space → Space}
    (hm : ContDiff ℝ ∞ m) (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u)
    {M A B R μ : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hμ : 0 ≤ μ)
    (hmG : SpatialGevreySup m M R) (haS : SpatialGevreySup a (A*μ) R) (huG : SpatialGevreyL2 u (B*μ) R) :
    let I := innerSL ℝ (E := Space)
    let U := (lsmul ℝ ℝ (E := Space)).flip
    SpatialGevreyL2 (fun x => ⟪m x,u x⟫_ℝ • a x)
      ((‖U‖*A*(‖I‖*M*B))*μ^2) (2*(2*R)) := by
  intro I U
  have hi := SpatialGevreyL2.bilinear I hm hu hM (mul_nonneg hB hμ) hR hmG huG
  have h := SpatialGevreyL2.bilinear U ha (hm.inner ℝ hu)
    (mul_nonneg hA hμ) (mul_nonneg (mul_nonneg (norm_nonneg I) hM) (mul_nonneg hB hμ))
    (by positivity) (spatialGevreySup_mono (mul_nonneg hA hμ) hR le_rfl (show R ≤ 2*R by linarith) haS) hi
  rw [show (‖U‖*A*(‖I‖*M*B))*μ^2 = ‖U‖*(A*μ)*(‖I‖*M*(B*μ)) by ring]
  exact h

end ChaplyginBlowup.Seed
