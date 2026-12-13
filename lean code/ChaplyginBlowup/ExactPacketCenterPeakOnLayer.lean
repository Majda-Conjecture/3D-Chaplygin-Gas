import ChaplyginBlowup.ExactPacketCenterShear
import ChaplyginBlowup.OuterExactLayerHistory

/-! At each actual layer target the center gradient uses the frame stored
on that layer and the same exact solution as its Newton correction. -/

noncomputable section

open Set InnerProductSpace EulerPacketNormalizedPrimary
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 14000000 in
theorem ClosedSeedNewtonSolution.center_peak_on_layer_target
    {T R μ z Y loss ν α : ℝ} {q N n : ℕ} {Z : SpaceTime → SoundState}
    {parent : ExactOuterLayer μ z n} {child : ExactOuterLayer μ z (n+1)}
    (correction : ClosedSeedNewtonSolution Z T (5/4) R
      ((outerLayerFrequency z n)^(-(N:ℝ)+loss)) q)
    (same : child.flow = correction.flow)
    (hμ : 0 < μ) (hq : 1 ≤ q) (hCutoff : loss+(q:ℝ)+20 ≤ N)
    (hSmooth : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space)))
    (hY : 4 ≤ Y) (hScale : Y^4 = outerLayerFrequency z n) (hMach : μ⁻¹ ≤ Y)
    (hν : 0 < ν) (hν₁ : ν ≤ 1)
    (φ : SpaceTime → ℝ) (a : SpaceTime → Space) (m u : Icc (0:ℝ) T → Space)
    (hOrigin : ∀ t : Icc (0:ℝ) T, φ (t,0) = 0)
    (hPhase : ∀ t : Icc (0:ℝ) T, HasFDerivAt (fun x => φ (t,x)) (innerSL ℝ (m t)) 0)
    (hAmplitude : ∀ t : Icc (0:ℝ) T, a (t,0) = (μ*α) • u t)
    (target : Icc (0:ℝ) T) (atTarget : (target:ℝ) = child.target)
    (hParent : child.parentGradient = μ⁻¹ • fderiv ℝ (parent.flow.v child.target) 0)
    (hNormal : unit (m target) = child.normal)
    (hDirection : unit (u target) = child.amplitudeDirection)
    (hHeight : α*(‖m target‖*‖u target‖)/ν = outerShearSize z (n+1)) :
    let f := outerLayerFrequency z n
    let fast (t : Icc (0:ℝ) T) :=
      (fderiv ℝ (fun x => φ (t,x)) 0).smulRight
        (deriv (ManuscriptPacketAngle.profile ν) (f*φ (t,0)) • a (t,0))
    (∀ t : Icc (0:ℝ) T, ‖fderiv ℝ (fun x => (Z (t,x)).fst) 0-
      fderiv ℝ (parent.flow.v t) 0-fast t‖ ≤ Y/f) →
    ∃ E : Space →L[ℝ] Space, ‖E‖ ≤ f^(-(1/4):ℝ) ∧
      spatialMatrixFrobeniusNorm E ≤ f^(-(1/4):ℝ) ∧
      fderiv ℝ (child.flow.v child.target) 0 =
        μ • (child.parentGradient+outerShearSize z (n+1) •
          (innerSL ℝ child.normal).smulRight child.amplitudeDirection+E) := by
  intro f fast hFinite
  obtain ⟨E,read⟩ := correction.center_velocity_shear_from_finite_packet hq hCutoff hSmooth
    hμ hY hScale hMach hν hν₁ parent.flow φ a m u hOrigin hPhase hAmplitude hFinite
  obtain ⟨hOp,hFrob,split⟩ := read target
  have physical := congrArg (fun A : Space →L[ℝ] Space => μ • A) split
  dsimp only at physical
  rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul, ← same, atTarget, ← hParent,
    hHeight, hNormal, hDirection] at physical
  exact ⟨E target,hOp,hFrob,physical⟩

end ChaplyginBlowup.Seed
