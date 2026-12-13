import ChaplyginBlowup.SoundDifferenceBalance

/-! Uniform first spatial derivative bounds give a local energy-rate bound. -/

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup

set_option maxHeartbeats 2000000 in
theorem soundDifferenceWork_le {v w q : Space → Space} {c p : Space → ℝ} {x : Space}
    {K : ℝ} (hK : 0 ≤ K)
    (hv : |divergence v x| ≤ K) (hw : |divergence w x| ≤ K)
    (hJ : ‖fderiv ℝ w x‖ ≤ K) (hc : ‖fderiv ℝ c x‖ ≤ K) :
    soundDifferenceWork v w c p q x ≤ (6*K)*soundDifferenceEnergy (p x) (q x) := by
  let E := soundDifferenceEnergy (p x) (q x)
  have hE : 0 ≤ E := soundDifferenceEnergy_nonneg _ _
  have hp : (p x)^2 ≤ 2*E := by dsimp only [E,soundDifferenceEnergy]; nlinarith [sq_nonneg ‖q x‖]
  have hq : ‖q x‖^2 ≤ 2*E := by dsimp only [E,soundDifferenceEnergy]; nlinarith [sq_nonneg (p x)]
  have h₁ : E * divergence v x ≤ K*E := by
    rw [mul_comm E]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hv) hE
  have h₂ : (p x)^2 * divergence w x ≤ K*(2*E) := calc
    _ ≤ (p x)^2 * K := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hw) (sq_nonneg _)
    _ = K * (p x)^2 := mul_comm _ _
    _ ≤ K * (2*E) := mul_le_mul_of_nonneg_left hp hK
  have h₃ : -⟪q x,fderiv ℝ w x (q x)⟫ ≤ K*(2*E) := calc
    _ ≤ |⟪q x,fderiv ℝ w x (q x)⟫| := neg_le_abs _
    _ ≤ ‖q x‖ * ‖fderiv ℝ w x (q x)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖q x‖ * (K*‖q x‖) := mul_le_mul_of_nonneg_left
      ((fderiv ℝ w x).le_of_opNorm_le hJ (q x)) (norm_nonneg _)
    _ = K * ‖q x‖^2 := by ring
    _ ≤ K*(2*E) := mul_le_mul_of_nonneg_left hq hK
  have h₄ : -(p x * fderiv ℝ c x (q x)) ≤ K*E := calc
    _ ≤ |p x * fderiv ℝ c x (q x)| := neg_le_abs _
    _ = |p x| * ‖fderiv ℝ c x (q x)‖ := by rw [abs_mul,Real.norm_eq_abs]
    _ ≤ |p x| * (K*‖q x‖) := mul_le_mul_of_nonneg_left
      ((fderiv ℝ c x).le_of_opNorm_le hc (q x)) (abs_nonneg _)
    _ = K*(|p x| * ‖q x‖) := by ring
    _ ≤ K*E := mul_le_mul_of_nonneg_left (abs_mul_norm_le_soundDifferenceEnergy (p x) (q x)) hK
  change E*divergence v x + (p x)^2*divergence w x -
    ⟪q x,fderiv ℝ w x (q x)⟫ - p x*fderiv ℝ c x (q x) ≤ (6*K)*E
  linarith only [h₁,h₂,h₃,h₄]

end ChaplyginBlowup
