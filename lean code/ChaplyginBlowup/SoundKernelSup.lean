import ChaplyginBlowup.SoundBoundedMollifier

/-! Estimate the actual smoothing operators in the sup norm using the
positive mass-one convolution kernel. -/

noncomputable section

open MeasureTheory Filter
open scoped BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

theorem soundBoundedMollifier_integral_of_repr (n : ℕ) (u : L²)
    {f : Space → AcousticFibre} (h : (u : Space → AcousticFibre) =ᵐ[volume] f) (x : Space) :
    soundBoundedMollifier n u x = ∫ y, spatialSmoothingKernel n y • f (y+x) := by
  rw [soundBoundedMollifier_apply]
  let k := spatialSmoothingKernel n
  let κ (y : Space) := k (-y)
  change (∫ y, κ (x-y) • u y) = _
  calc
    _ = ∫ y, κ (x-y) • f y := integral_congr_ae
      (h.mono fun y hy => congrArg (κ (x-y) • ·) hy)
    _ = ∫ y, κ (x-(y+x)) • f (y+x) :=
      (integral_add_right_eq_self (fun y : Space => κ (x-y) • f y) x).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [show x-(y+x) = -y by abel]
      simp only [κ,k,neg_neg]

theorem soundBoundedMollifier_norm_sub_le (n : ℕ) (u : L²)
    {f : Space → AcousticFibre} (hf : Continuous f)
    (h : (u : Space → AcousticFibre) =ᵐ[volume] f)
    (x : Space) (p : AcousticFibre) {M : ℝ} (hM : 0 ≤ M)
    (hDist : ∀ y, ‖y‖ ≤ smoothingRadius n → ‖f (y+x)-p‖ ≤ M) :
    ‖soundBoundedMollifier n u x-p‖ ≤ M := by
  let k := spatialSmoothingKernel n
  have hC : Continuous k := (spatialSmoothingKernel_smooth n).continuous
  have hK : HasCompactSupport k := spatialSmoothingKernel_compact n
  have hI : Integrable k volume := hC.integrable_of_hasCompactSupport hK
  have hF : Integrable (fun y => k y • f (y+x)) volume :=
    (hC.smul (hf.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport hK.smul_right
  have hEq : soundBoundedMollifier n u x-p = ∫ y, k y • (f (y+x)-p) := by
    rw [soundBoundedMollifier_integral_of_repr n u h x]
    simp_rw [smul_sub]
    rw [integral_sub hF (hI.smul_const p),integral_smul_const,spatialSmoothingKernel_mass n,one_smul]
  rw [hEq]
  calc
    _ ≤ ∫ y, k y*M := by
      apply norm_integral_le_of_norm_le (hI.mul_const M)
      filter_upwards with y
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (spatialSmoothingKernel_nonneg n y)]
      change k y*‖f (y+x)-p‖ ≤ k y*M
      by_cases hy : k y = 0
      · rw [hy,zero_mul,zero_mul]
      · apply mul_le_mul_of_nonneg_left _ (spatialSmoothingKernel_nonneg n y)
        exact hDist y <| le_of_lt <| by
          simpa only [Metric.mem_ball,dist_zero_right] using spatialSmoothingKernel_support n hy
    _ = M := by rw [integral_mul_const,spatialSmoothingKernel_mass n,one_mul]

theorem soundDoubleMollifier_error_le (n : ℕ) (u : L²)
    {f g : Space → AcousticFibre} (hf : Continuous f)
    (h : (u : Space → AcousticFibre) =ᵐ[volume] f)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hDiff : ∀ x, ‖f x-g x‖ ≤ A)
    (hLip : ∀ x y, ‖g y-g x‖ ≤ B*‖y-x‖) (x : Space) :
    ‖soundBoundedMollifier n (spatialMollifier n u) x-g x‖ ≤ A+2*B*smoothingRadius n := by
  have hr : 0 ≤ smoothingRadius n := (smoothingRadius_pos n).le
  have hStep (z y : Space) (hy : ‖y‖ ≤ smoothingRadius n) :
      ‖g (y+z)-g z‖ ≤ B*smoothingRadius n := by
    refine (hLip z (y+z)).trans ?_
    simpa only [add_sub_cancel_right] using mul_le_mul_of_nonneg_left hy hB
  have hFirst (z : Space) : ‖soundBoundedMollifier n u z-g z‖ ≤ A+B*smoothingRadius n := by
    apply soundBoundedMollifier_norm_sub_le n u hf h z (g z) (add_nonneg hA (mul_nonneg hB hr))
    intro y hy
    rw [show f (y+z)-g z = (f (y+z)-g (y+z))+(g (y+z)-g z) by abel]
    exact (norm_add_le _ _).trans (add_le_add (hDiff _) (hStep z y hy))
  apply soundBoundedMollifier_norm_sub_le n (spatialMollifier n u) (soundBoundedMollifier n u).continuous
    (soundBoundedMollifier_ae n u) x (g x) (by positivity)
  intro y hy
  rw [show soundBoundedMollifier n u (y+x)-g x =
    (soundBoundedMollifier n u (y+x)-g (y+x))+(g (y+x)-g x) by abel]
  exact ((norm_add_le _ _).trans (add_le_add (hFirst _) (hStep x y hy))).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
