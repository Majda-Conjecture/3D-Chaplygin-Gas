import ChaplyginBlowup.SoundProfileKnownSource
import ChaplyginBlowup.ProfileAngularPrimitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The mean of the first interaction with the longitudinal profile uses
the true zero-mean angular inverse in the paper. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Angle

theorem average_normalizedPrimitive_mul_deriv {p : ℝ} (hp : 0 < p) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hPer : Function.Periodic f p) (hZero : averageOf p f = 0) :
    averageOf p (fun θ => normalizedPrimitive p f θ * deriv f θ) =
      -averageOf p (fun θ => f θ * f θ) := by
  let A := normalizedPrimitive p f
  let E (θ : ℝ) := A θ*f θ
  have hD (θ : ℝ) : HasDerivAt E (f θ*f θ + A θ*deriv f θ) θ := by
    have h1 := normalizedPrimitive_hasDerivAt p hf.continuous θ
    have hf' := (hf.differentiable (by simp) θ).hasDerivAt
    exact (h1.mul hf').congr_deriv (by ring)
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun θ =>
    (normalizedPrimitive_hasDerivAt p hf.continuous θ).continuousAt
  have hI₁ : IntervalIntegrable (fun θ => f θ*f θ) volume 0 p :=
    (hf.continuous.mul hf.continuous).intervalIntegrable 0 p
  have hI₂ : IntervalIntegrable (fun θ => A θ*deriv f θ) volume 0 p :=
    (hA.mul hf.continuous_deriv_one).intervalIntegrable 0 p
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hD θ) (hI₁.add hI₂)
  change (∫ θ in 0..p, f θ*f θ + A θ*deriv f θ) = E p-E 0 at h
  have ha : A p = A 0 := by
    simpa only [zero_add] using (normalizedPrimitive_periodic hp hf.continuous hPer hZero) 0
  have hf₁ : f p = f 0 := by simpa only [zero_add] using hPer 0
  have hE : E p = E 0 := congrArg₂ (·*·) ha hf₁
  rw [hE,sub_self,intervalIntegral.integral_add hI₁ hI₂] at h
  have he : (∫ θ in 0..p, A θ*deriv f θ) = -(∫ θ in 0..p, f θ*f θ) := by linarith only [h]
  change p⁻¹*(∫ θ in 0..p, A θ*deriv f θ) = -(p⁻¹*(∫ θ in 0..p, f θ*f θ))
  rw [he,mul_neg]

end ChaplyginBlowup.Angle

namespace ChaplyginBlowup.Acoustic

theorem profileKnownForce_two (m : Space) (V : ℕ → SoundProfile) (z : SpaceTime × ℝ) :
    profileKnownForce 2 m V z = soundSpaceOperator (V 1 z) (profileSlowJet (V 1) z) := by
  have hslow : profileLevelPairs 1 (2-1) 2 = {(1,1)} := by decide
  have hfast : profileLevelPairs 2 (2-1) (2+1) = ∅ := by decide
  simp only [profileKnownForce,hslow,hfast,Finset.sum_singleton,Finset.sum_empty,add_zero]

end ChaplyginBlowup.Acoustic
