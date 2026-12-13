import ChaplyginBlowup.OuterSummationBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The sign split of the first packet has two distinct small factors.
On the later window it gains the narrow angular slope bound. On the
earlier window it gains the original small-ray factor. -/

noncomputable section

open Filter Set
open scoped Topology

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 13000000 in
theorem eventually_first_signed_curvature_pays_window (D η : ℝ) (hD : 0 ≤ D) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ {μ T B Θ : ℝ}, 0 ≤ μ → 0 ≤ T → μ*T ≤ 1 →
      1 ≤ B → Real.log B ≤ D*(1+Real.log x) → 0 ≤ Θ → Θ ≤ 4*x^2 →
      let z := x^(1/4:ℝ)
      let σ := Real.sqrt ((x^2)⁻¹)
      let leading := 2*μ^2*Real.exp z*B*
        (Real.exp (-8*z)*(64*Real.exp 6)+8232*Real.exp 9*Θ^5*Real.exp (-(1/(4*σ))))
      leading*T^2/Real.pi^2 ≤ η/2 := by
  let C₁ := 128*Real.exp 6*Real.exp D
  let C₂ := 16464*Real.exp 9*(4:ℝ)^5*Real.exp D
  let A (x : ℝ) := C₁*(x^D*Real.exp (-7*x^(1/4:ℝ)))
  let E (x : ℝ) := C₂*(x^(D+10)*Real.exp (-(1/8:ℝ)*x))
  have hA : Tendsto A atTop (𝓝 0) := by
    simpa only [A,mul_zero] using
      (stretched_exponential_dominates_power (by norm_num : (0:ℝ) < 1/4)
        (by norm_num : (0:ℝ) < 7) D).const_mul C₁
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E,Real.rpow_one,mul_zero] using
      (stretched_exponential_dominates_power (by norm_num : (0:ℝ) < 1)
        (by norm_num : (0:ℝ) < 1/8) (D+10)).const_mul C₂
  have hBoth : Tendsto (fun x => A x+E x) atTop (𝓝 0) := by simpa only [add_zero] using hA.add hE
  filter_upwards [eventually_ge_atTop (16:ℝ),hBoth.eventually (Iio_mem_nhds (show 0 < η/2 by positivity))] with x hx hpay
  intro μ T B Θ hμ hT hμT hB hBlog hΘ hΘle z σ leading
  have hx₁ := (by norm_num : (1:ℝ) ≤ 16).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hz : 1 ≤ z := Real.one_le_rpow hx₁ (by norm_num)
  have hz₀ := zero_le_one.trans hz
  have hBcap : B ≤ Real.exp D*x^D := by
    rw [Real.rpow_def_of_pos hx₀,← Real.exp_add,← Real.exp_log (zero_lt_one.trans_le hB)]
    apply Real.exp_le_exp.mpr
    linarith only [hBlog]
  have hσ : σ = x⁻¹ := by
    dsimp only [σ]
    rw [← inv_pow,Real.sqrt_sq (inv_nonneg.mpr hx₀.le)]
  have hEarly : -(1/(4*σ)) = -(1/4:ℝ)*x := by
    rw [hσ]
    field_simp [hx₀.ne']
  have hZ : 8*z ≤ x := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 16) hx (by norm_num : (0:ℝ) ≤ 3/4)
    have n : (16:ℝ)^(3/4:ℝ) = 8 := by
      rw [show (16:ℝ) = (2:ℝ)^(4:ℕ) by norm_num,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num [Real.rpow_ofNat]
    rw [n] at h
    calc
      _ ≤ x^(3/4:ℝ)*z := mul_le_mul_of_nonneg_right h hz₀
      _ = x := by dsimp only [z]; rw [← Real.rpow_add hx₀]; norm_num
  have hΘ₅ : Θ^5 ≤ (4:ℝ)^5*x^10 := by
    exact (pow_le_pow_left₀ hΘ hΘle 5).trans_eq (by ring)
  have hEarlyProduct : Real.exp z*Real.exp (-(1/(4*σ))) ≤ Real.exp (-(1/8:ℝ)*x) := by
    rw [hEarly,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hZ])
  have late : 2*(Real.exp z*B)*(Real.exp (-8*z)*(64*Real.exp 6)) ≤ A x := calc
    _ = (128*Real.exp 6)*B*(Real.exp z*Real.exp (-8*z)) := by ring
    _ ≤ (128*Real.exp 6)*(Real.exp D*x^D)*Real.exp (-7*z) := by
      rw [← Real.exp_add,show z+ -8*z = -7*z by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBcap (by positivity)) (Real.exp_nonneg _)
    _ = A x := by dsimp only [A,C₁,z]; ring
  have early : 2*(Real.exp z*B)*(8232*Real.exp 9*Θ^5*Real.exp (-(1/(4*σ)))) ≤ E x := calc
    _ = (16464*Real.exp 9)*(B*Θ^5)*(Real.exp z*Real.exp (-(1/(4*σ)))) := by ring
    _ ≤ (16464*Real.exp 9)*((Real.exp D*x^D)*((4:ℝ)^5*x^10))*Real.exp (-(1/8:ℝ)*x) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hBcap hΘ₅
        (pow_nonneg hΘ 5) (by positivity)) (by positivity)) hEarlyProduct (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (by positivity)
    _ = E x := by
      dsimp only [E,C₂]
      rw [show x^(D+10) = x^D*x^(10:ℕ) by rw [Real.rpow_add hx₀,Real.rpow_ofNat]]
      ring
  have c : 0 ≤ leading*T^2 := by dsimp only [leading]; positivity
  have pi : 1 ≤ Real.pi^2 := one_le_pow₀ (by linarith only [Real.pi_gt_three])
  refine (div_le_self c pi).trans ?_
  have hTimeSq : (μ*T)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (mul_nonneg hμ hT) hμT 2
  calc
    _ = (μ*T)^2*(2*(Real.exp z*B)*(Real.exp (-8*z)*(64*Real.exp 6))+
        2*(Real.exp z*B)*(8232*Real.exp 9*Θ^5*Real.exp (-(1/(4*σ))))) := by dsimp only [leading]; ring
    _ ≤ A x+E x := calc
      _ ≤ (μ*T)^2*(A x+E x) := mul_le_mul_of_nonneg_left (add_le_add late early) (sq_nonneg _)
      _ ≤ _ := mul_le_of_le_one_left (by dsimp only [A,E,C₁,C₂]; positivity) hTimeSq
    _ ≤ η/2 := le_of_lt hpay

end ChaplyginBlowup.Seed
