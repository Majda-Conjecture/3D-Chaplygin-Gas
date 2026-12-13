import ChaplyginBlowup.ManuscriptInverseNorm
import ChaplyginBlowup.WeightedBackgroundDerivativeFactor

/-! Normalize the off-shell spatial coefficient and add the time-rate
coefficient. The single high factor still uses total order (j+2). -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

theorem weightedNewtonBackgroundCoefficient_le_of_offShellBound
    {T P C : ℝ} (hP : 1 ≤ P) (hC : 0 ≤ C) (d j : ℕ)
    (V V₁ Z Z₁ : List Space → Trace T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (hBackground : weightedInverseBackgroundSobolevNorm j V Γ Ebg ≤
      C*P^(d*(j+1)^2)*Real.exp (127*((j:ℝ)+1)^3)*
        (1+‖spatialSobolevTraceSize V (j+2)‖+‖spatialSobolevTraceSize V₁ (j+1)‖))
    (hWeight : 1+‖spatialSobolevTraceSize V (j+2)‖+‖spatialSobolevTraceSize V₁ (j+1)‖ ≤
      (2:ℝ)^(2*(j+2)+4*(j+3)^3)*
        (1+‖spatialSobolevTraceSize Z (j+2)‖+‖spatialSobolevTraceSize Z₁ (j+1)‖)) :
    manuscriptBackgroundSobolevNorm j V Γ Ebg+
      (‖spatialSobolevTraceSize V j‖+‖spatialSobolevTraceSize V₁ (j-1)‖) ≤
      (1+angularFourierFactor*C)*P^(d*(j+1)^2)*Real.exp (239*((j:ℝ)+1)^3)*
        (1+‖spatialSobolevTraceSize Z (j+2)‖+‖spatialSobolevTraceSize Z₁ (j+1)‖) := by
  let x : ℝ := (j:ℝ)+1
  let N := ‖spatialSobolevTraceSize V (j+2)‖
  let N₁ := ‖spatialSobolevTraceSize V₁ (j+1)‖
  let B := 1+‖spatialSobolevTraceSize Z (j+2)‖+‖spatialSobolevTraceSize Z₁ (j+1)‖
  let W := weightedInverseBackgroundSobolevNorm j V Γ Ebg
  let Q := P^(d*(j+1)^2)
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hx₃ : x ≤ x^3 := by simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ 3)
  have hlin : ((j:ℝ)+2) ≤ 2*x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hcub : ((j:ℝ)+3)^3 ≤ 27*x^3 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+3)
      (show (j:ℝ)+3 ≤ 3*x by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) j]) 3
    exact h.trans_eq (by ring)
  have hTwo : (2:ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hExp : (2:ℝ)^(2*(j+2)+4*(j+3)^3) ≤ Real.exp (112*x^3) := by
    calc
      _ ≤ Real.exp 1^(2*(j+2)+4*(j+3)^3) := pow_le_pow_left₀ zero_le_two hTwo _
      _ = Real.exp (2*((j:ℝ)+2)+4*((j:ℝ)+3)^3) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hx₃,hlin,hcub])
  have hQB : 1 ≤ Q := one_le_pow₀ hP
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hWeight' : 1+N+N₁ ≤ Real.exp (112*x^3)*B :=
    hWeight.trans (mul_le_mul_of_nonneg_right hExp hB)
  have hW : W ≤ C*Q*Real.exp (127*x^3)*(1+N+N₁) := hBackground
  have hVL : ‖spatialSobolevTraceSize V j‖ ≤ N :=
    norm_spatialSobolevTraceSize_monotone V (by omega)
  have hVL₁ : ‖spatialSobolevTraceSize V₁ (j-1)‖ ≤ N₁ :=
    norm_spatialSobolevTraceSize_monotone V₁ (by omega)
  have hα := angularFourierFactor_pos.le
  have hBase : 1 ≤ Q*Real.exp (127*x^3) := one_le_mul_of_one_le_of_one_le hQB
    (Real.one_le_exp (by positivity))
  rw [manuscriptBackgroundSobolevNorm_eq]
  change 1+angularFourierFactor*(W-1)+_ ≤ _
  calc
    _ ≤ (1+N+N₁)+angularFourierFactor*W := by
      have hDecrease : angularFourierFactor*(W-1) ≤ angularFourierFactor*W :=
        mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hα
      linarith only [hDecrease,hVL,hVL₁]
    _ ≤ (Q*Real.exp (127*x^3))*(1+N+N₁)+
        angularFourierFactor*(C*Q*Real.exp (127*x^3)*(1+N+N₁)) :=
      add_le_add (le_mul_of_one_le_left (by dsimp only [N,N₁]; positivity) hBase)
        (mul_le_mul_of_nonneg_left hW hα)
    _ = (1+angularFourierFactor*C)*Q*Real.exp (127*x^3)*(1+N+N₁) := by ring
    _ ≤ (1+angularFourierFactor*C)*Q*Real.exp (127*x^3)*(Real.exp (112*x^3)*B) :=
      mul_le_mul_of_nonneg_left hWeight'
        (mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hQB)) (Real.exp_nonneg _))
    _ = (1+angularFourierFactor*C)*Q*(Real.exp (127*x^3)*Real.exp (112*x^3))*B := by ring
    _ = _ := by
      rw [← Real.exp_add,show 127*x^3+112*x^3 = 239*x^3 by ring]

end ChaplyginBlowup.Acoustic
