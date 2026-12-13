import ChaplyginBlowup.OuterOldWindowFromCorrection
import ChaplyginBlowup.OuterHistoryBounds

/-! Pay both the approximate packet on its history interval and the
actual finite-profile Newton correction out of the same frequency. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Acoustic

def outerOldWindowOrderConstant (q : ℕ) : ℝ :=
  (1+(2:ℝ)^q*(‖acousticVectorL2‖+‖acousticScalarL2‖)*(2:ℝ)^q)*
    (1+(2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)/Sobolev.angularFourierFactor)

theorem outerOldWindowOrderConstant_pos (q : ℕ) : 0 < outerOldWindowOrderConstant q := by
  unfold outerOldWindowOrderConstant
  have := Sobolev.angularFourierFactor_pos
  positivity

theorem outerOldWindowCorrectionCost_le_orderConstant (q : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    outerOldWindowCorrectionCost q A B ≤ outerOldWindowOrderConstant q*(A+B) := by
  let L := (2:ℝ)^q*(‖acousticVectorL2‖+‖acousticScalarL2‖)*(2:ℝ)^q
  let J := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)/Sobolev.angularFourierFactor
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; have := Sobolev.angularFourierFactor_pos; positivity
  have hCost : outerOldWindowCorrectionCost q A B = L*(A+J*B) := by
    unfold outerOldWindowCorrectionCost L J
    ring
  rw [hCost]
  change L*(A+J*B) ≤ (1+L)*(1+J)*(A+B)
  have hInside : A+J*B ≤ (1+J)*(A+B) :=
    by nlinarith only [mul_nonneg hJ hA,hB]
  calc
    _ ≤ L*((1+J)*(A+B)) := mul_le_mul_of_nonneg_left hInside hL
    _ ≤ (1+L)*((1+J)*(A+B)) := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (mul_nonneg (add_nonneg zero_le_one hJ) (add_nonneg hA hB))
    _ = _ := by ring

/-- Bounds on the approximation and the Newton radius give the old-window
cost of the exact update. The residual exponent uses the same N, G and
frequency that occur in the finite-profile correction theorem. -/
theorem outerOldWindowCorrectionCost_le_inverse_frequency
    (q N : ℕ) {freq width amplitude coefficient shift Cq G A : ℝ}
    (hf : 16 ≤ freq) (hw : width ∈ Ioc (0:ℝ) 1)
    (ham : 0 < amplitude) (hCoeff : 1 ≤ coefficient) (hA : 0 ≤ A)
    (hApprox : A ≤ coefficient*(amplitude*freq^q*width^(-(q:ℝ))+
      freq^(-2:ℝ)*width^(-(q:ℝ))))
    (hCorrection : Cq*G ≤ shift*Real.log freq) (hGap : 4 ≤ (N:ℝ)-shift)
    (hLeading : Real.log ((outerOldWindowOrderConstant q*coefficient)*amplitude*freq^q*
      width^(-(q:ℝ))) ≤ -2*Real.log freq)
    (hLoss : Real.log ((outerOldWindowOrderConstant q*coefficient)*width^(-(q:ℝ))) ≤
      (1/4)*Real.log freq) :
    outerOldWindowCorrectionCost q A (Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) ≤ freq⁻¹ := by
  let K := outerOldWindowOrderConstant q
  let gap := (N:ℝ)-shift
  have hK : 0 < K := outerOldWindowOrderConstant_pos q
  have hf₀ : 0 < freq := (by norm_num : (0:ℝ) < 16).trans_le hf
  have hNewton : Real.exp (-((N:ℝ)*Real.log freq)+Cq*G) ≤ coefficient*freq^(-gap) := calc
    _ ≤ Real.exp (Real.log freq*(-gap)) := Real.exp_le_exp.mpr (by dsimp only [gap]; nlinarith only [hCorrection])
    _ = freq^(-gap) := (Real.rpow_def_of_pos hf₀ _).symm
    _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hf₀.le _) hCoeff
  calc
    _ ≤ K*(A+Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) :=
      outerOldWindowCorrectionCost_le_orderConstant q hA (Real.exp_nonneg _)
    _ ≤ K*(coefficient*(amplitude*freq^q*width^(-(q:ℝ))+freq^(-2:ℝ)*width^(-(q:ℝ)))+
        coefficient*freq^(-gap)) := mul_le_mul_of_nonneg_left (add_le_add hApprox hNewton) hK.le
    _ = (K*coefficient)*(amplitude*freq^q*width^(-(q:ℝ))+freq^(-2:ℝ)*width^(-(q:ℝ))+freq^(-gap)) := by ring
    _ ≤ _ := outerHistory_packet_error_le hf hw ham (mul_pos hK (zero_lt_one.trans_le hCoeff))
      hGap q hLeading hLoss

end ChaplyginBlowup.Acoustic
