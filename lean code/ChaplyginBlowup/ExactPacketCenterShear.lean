import ChaplyginBlowup.ExactPacketSpatialVelocityGradient
import ChaplyginBlowup.ManuscriptLeadingCenterMatrix

/-! The center derivative of the literal angular wave and the error
of the actual Newton solution are read on the same closed slab. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace EulerPacketNormalizedPrimary
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic

/-- The velocity of the supplied correction has the manuscript's
rank-one center shear on every slice, with the quarter-frequency error
in both operator and Frobenius norm. -/
theorem ClosedSeedNewtonSolution.center_velocity_shear_from_finite_packet
    {T R μ f Y loss ν α : ℝ} {q N : ℕ} {Z : SpaceTime → SoundState}
    (correction : ClosedSeedNewtonSolution Z T (5/4) R (f^(-(N:ℝ)+loss)) q)
    (hq : 1 ≤ q) (hCutoff : loss+(q:ℝ)+20 ≤ N)
    (hSmooth : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space)))
    (hμ : 0 < μ) (hY : 4 ≤ Y) (hScale : Y^4 = f) (hMach : μ⁻¹ ≤ Y)
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (parent : Flow)
    (φ : SpaceTime → ℝ) (a : SpaceTime → Space) (m u : Icc (0:ℝ) T → Space)
    (hOrigin : ∀ t : Icc (0:ℝ) T, φ (t,0) = 0)
    (hPhase : ∀ t : Icc (0:ℝ) T, HasFDerivAt (fun x => φ (t,x)) (innerSL ℝ (m t)) 0)
    (hAmplitude : ∀ t : Icc (0:ℝ) T, a (t,0) = (μ*α) • u t) :
    let fast (t : Icc (0:ℝ) T) :=
      (fderiv ℝ (fun x => φ (t,x)) 0).smulRight
        (deriv (ManuscriptPacketAngle.profile ν) (f*φ (t,0)) • a (t,0))
    let height (t : Icc (0:ℝ) T) := α*(‖m t‖*‖u t‖)/ν
    (∀ t : Icc (0:ℝ) T, ‖fderiv ℝ (fun x => (Z (t,x)).fst) 0-
      fderiv ℝ (parent.v t) 0-fast t‖ ≤ Y/f) →
    ∃ E : Icc (0:ℝ) T → Space →L[ℝ] Space,
      ∀ t, ‖E t‖ ≤ f^(-(1/4):ℝ) ∧ spatialMatrixFrobeniusNorm (E t) ≤ f^(-(1/4):ℝ) ∧
        μ⁻¹ • fderiv ℝ (correction.flow.v t) 0 =
          μ⁻¹ • fderiv ℝ (parent.v t) 0+
            height t • (innerSL ℝ (unit (m t))).smulRight (unit (u t))+E t := by
  intro fast height hFinite
  let E (t : Icc (0:ℝ) T) := μ⁻¹ •
    (fderiv ℝ (correction.flow.v t) 0-fderiv ℝ (parent.v t) 0-fast t)
  refine ⟨E,?_⟩
  intro t
  have actual := correction.slow_velocity_gradient_from_finite_packet hq hCutoff hSmooth
    hμ hY hScale hMach (Function.uncurry parent.v) t 0 (fast t) (hFinite t)
  have matrix : fast t = (μ*height t) • (innerSL ℝ (unit (m t))).smulRight (unit (u t)) :=
    manuscript_leading_center_matrix (freq := f) (μ := μ) (α := α)
      (φ := fun x => φ (t,x)) (a := fun x => a (t,x)) (m := m t) (u := u t)
      hν hν₁ (hOrigin t) (hPhase t) (hAmplitude t)
  have scale : μ⁻¹ • fast t = height t • (innerSL ℝ (unit (m t))).smulRight (unit (u t)) := by
    rw [matrix,smul_smul,← mul_assoc,inv_mul_cancel₀ hμ.ne',one_mul]
  refine ⟨actual.1,actual.2.1,?_⟩
  have split : μ⁻¹ • fderiv ℝ (correction.flow.v t) 0 =
      μ⁻¹ • fderiv ℝ (parent.v t) 0+μ⁻¹ • fast t+E t :=
    actual.2.2
  rw [scale] at split
  exact split

end ChaplyginBlowup.Seed
