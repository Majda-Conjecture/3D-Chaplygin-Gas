import ChaplyginBlowup.SoundProfileClosedIdentification
import ChaplyginBlowup.FirstPacketActualParentFlow
import ChaplyginBlowup.OuterSeedFirstPacketProfiles

/-! Hand a completed prefix on the closed inverse background back to
the original parent and ray, retaining the literal same profile functions. -/

noncomputable section
open Set InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- This identifies an already constructed common prefix; it does not
assume or assert existence of a completed prefix without its input P. -/
theorem FirstOuterRayPhysicalFlow.exists_same_prefix_on_original_parent
    {μ S ℓ K aWt R : ℝ} {N : ℕ} {f : Flow} {support : Set Space}
    {amp : Icc (0:ℝ) (S/μ) → ℝ} {a : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry f.v))
    (A : ClosedSoundVelocityRepresentatives ray.time_pos (3/4)
      (fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) (Function.uncurry f.v))
    (Ψ : ℝ → Space ≃ₜ Space) (same : EqOn Ψ ray.maps (Icc 0 (S/μ))) :
    let T := S/μ
    let X₀ (w : SpaceTime) := ray.maps w.1 w.2
    let Y₀ (w : SpaceTime) := (ray.maps w.1).symm w.2
    let φ (w : SpaceTime) := innerSL ℝ n₀ (Y₀ w)
    let normal (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint n₀
    let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
    ∀ P : ClosedSoundProfilePrefix T aWt R N N (fun w => Ψ w.1 w.2) normal support
      (fun w => (A.V w,A.C w)) φ amp leading,
    ∃ Q : ClosedSoundProfilePrefix T aWt R N N X₀ normal support
      (fun w => (f.v w.1 w.2,(f.ρ w.1 w.2)⁻¹)) φ amp leading,
      Q.mean = P.mean ∧ Q.oscillation = P.oscillation ∧ Q.A = P.A ∧ Q.r = P.r ∧
      Q.meanCap = P.meanCap ∧ Q.oscillationCap = P.oscillationCap ∧
      ∀ U UA, Q.CommonCostBound U UA ↔ P.CommonCostBound U UA := by
  intro T X₀ Y₀ φ normal leading P
  exact P.exists_same_profiles_on_closed_identification
    (fun w hw => (congrArg (fun M : Space ≃ₜ Space => M w.2) (same hw.1)).symm)
    (fun w hw => (Prod.ext (A.velocity_agree hw) (A.sound_eq hw)).symm)

end ChaplyginBlowup.Seed
