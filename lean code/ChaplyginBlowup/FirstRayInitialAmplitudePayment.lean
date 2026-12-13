import ChaplyginBlowup.PhysicalGeometryInitialUnitScale
import ChaplyginBlowup.OpenAIGeometry.Assembly
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! At the first clock the small initial amplitude beats the
phase-graph frequency loss on the old time window. -/

noncomputable section

open Set EulerPacketMovingFrame

namespace ChaplyginBlowup.Ray

theorem physicalGeometry_first_initial_amplitude_le_exp
    {ι : Type*} {D : PhysicalGeometryData ι} {F F₁ Z Z₁ : ℝ → ℝ}
    (geo : PhysicalGeometryConclusion D F F₁ Z Z₁)
    {X z : ℝ} (hz : 1 ≤ z) (hX : z^4 = X)
    (hΘ : D.Θ ≤ 4*X^2) (hσ : D.σ = Real.sqrt ((X^2)⁻¹))
    (ht : D.t₀ ∈ D.S) (hUnit : ‖D.r D.center D.t₀‖ = 1)
    (hRadius : D.δ ≤ 1) (hChild : D.hchild = Real.exp z) :
    D.amplitude ≤ Real.exp ((9+Real.log 32)*z-X/4) := by
  have hp := zero_lt_one.trans_le hz
  have hx : 0 < X := hX ▸ pow_pos hp 4
  have scale := ChaplyginBlowup.Ray.PhysicalGeometryData.initial_scale_lower_of_unit D ht D.center hUnit
  have hΘ₀ := D.Theta_pos.le
  have paid : 4*D.Θ*D.δ*D.hchild/D.s₀ ≤ 32*X^2*Real.exp z := by
    apply (div_le_iff₀ D.ray_scale_pos).mpr
    have ha : 4*D.Θ*D.δ ≤ 4*D.Θ :=
      mul_le_of_le_one_right (mul_nonneg (by norm_num) hΘ₀) hRadius
    rw [hChild]
    calc
      _ ≤ (4*(4*X^2))*Real.exp z := mul_le_mul_of_nonneg_right
        (ha.trans (mul_le_mul_of_nonneg_left hΘ (by norm_num))) (Real.exp_nonneg _)
      _ = (32*X^2*Real.exp z)*((1:ℝ)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left scale (by positivity)
  have hSigma : D.σ = X⁻¹ := by
    rw [hσ,← inv_pow,Real.sqrt_sq (inv_nonneg.mpr hx.le)]
  have e : -(1/(4*D.σ)) = -(X/4) := by rw [hSigma]; field_simp [hx.ne']
  have hLog : Real.log X ≤ 4*z := by
    rw [← hX,Real.log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos hp]
  have log32 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 32)
  have h := geo.amplitude_exponential
  rw [e] at h
  refine h.trans ((mul_le_mul_of_nonneg_right paid (Real.exp_nonneg _)).trans ?_)
  calc
    _ = Real.exp (Real.log 32+2*Real.log X+z-X/4) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 32),
        show 2*Real.log X = ((2:ℕ):ℝ)*Real.log X from rfl,Real.exp_nat_mul,Real.exp_log hx]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hLog,le_mul_of_one_le_right log32 hz])

theorem first_ray_initial_amplitude_pays_history
    {z C α : ℝ} {q : ℕ} (hz : 1 ≤ z) (hC : 0 ≤ C)
    (hq : (q:ℝ) ≤ z)
    (hsmall : 4*(C+(9+Real.log 32)+3) ≤ z)
    (hAmplitude : α ≤ Real.exp ((9+Real.log 32)*z-z^4/4)) :
    let f := z^(3/2:ℝ)
    let freq := Real.exp f
    Real.exp (C*z)*α*freq^q ≤ freq^(-2:ℝ) := by
  intro f freq
  have hz₀ := zero_le_one.trans hz
  have hF : 0 ≤ f := Real.rpow_nonneg hz₀ _
  have hF₂ : f ≤ z^2 := by
    simpa only [f,Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (3:ℝ)/2 ≤ 2)
  have hLog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 32)
  let D := C+(9+Real.log 32)
  have hD : 0 ≤ D := by dsimp only [D]; linarith only [hC,hLog]
  have hTwo : (q:ℝ)+2 ≤ 3*z := by linarith only [hq,hz]
  have qcost : ((q:ℝ)+2)*f ≤ 3*z^3 := calc
    _ ≤ (3*z)*z^2 := mul_le_mul hTwo hF₂ hF (by positivity)
    _ = _ := by ring
  have hZ : z ≤ z^3 := by simpa only [pow_one] using pow_le_pow_right₀ hz (by decide : 1 ≤ 3)
  have paid : D*z+((q:ℝ)+2)*f ≤ z^4/4 := calc
    _ ≤ D*z^3+3*z^3 := add_le_add (mul_le_mul_of_nonneg_left hZ hD) qcost
    _ = (D+3)*z^3 := by ring
    _ ≤ (z/4)*z^3 := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith only [hsmall]) (pow_nonneg hz₀ _)
    _ = _ := by ring
  have hFreq : 0 < freq := Real.exp_pos _
  have hExp : freq^(-2:ℝ) = Real.exp (-(2*f)) := by
    rw [Real.rpow_def_of_pos hFreq,show Real.log freq = f from Real.log_exp _,mul_neg,mul_comm]
  calc
    _ ≤ Real.exp (C*z)*Real.exp ((9+Real.log 32)*z-z^4/4)*freq^q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAmplitude (Real.exp_nonneg _)) (pow_nonneg hFreq.le _)
    _ = Real.exp (D*z-z^4/4+(q:ℝ)*f) := by
      rw [show freq = Real.exp f from rfl,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
      congr 1
      dsimp only [D]
      ring
    _ ≤ _ := by rw [hExp]; apply Real.exp_le_exp.mpr; linarith only [paid]

end ChaplyginBlowup.Ray
