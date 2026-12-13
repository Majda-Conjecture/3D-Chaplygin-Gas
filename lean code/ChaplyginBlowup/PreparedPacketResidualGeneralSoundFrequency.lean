import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mass, differentiated momentum residual and enthalpy remainder
in Proposition 5.6 retain the actual positive sound lower bound. Its
inverse is paid by the same quarter-frequency budget, without changing
the original residual order or curvature fractions. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxRecDepth 4000 in
theorem preparedPacket_residual_margins_of_quarter_frequency_with_sound_lower
    {freq Y T B Cmass Cmom jacobian remainder η d : ℝ}
    (hf : 1 ≤ freq) (hY : 1 ≤ Y) (scale : Y^4 = freq)
    (_hη : 0 < η) (massGate : 12/freq ≤ η) (remainderGate : 8/Y ≤ η)
    (hd : 0 < d) (hdPay : d⁻¹ ≤ Y)
    (hT : 0 ≤ T) (hTPay : T ≤ Y) (hBPay : B ≤ Y)
    (hMass : 0 ≤ Cmass) (hMassPay : Cmass ≤ Y)
    (hMom : 0 ≤ Cmom) (hMomPay : Cmom ≤ Y)
    (hJ : 0 ≤ jacobian) (hJPay : jacobian ≤ Y)
    (hRem : 0 ≤ remainder) (hRemPay : remainder ≤ Y)
    (N : ℕ) (hN : 6 ≤ N) :
    let M := (freq⁻¹)^N*(Cmass/d)
    let E := (freq⁻¹)^N*(freq*(max 1 B*Cmom))
    M ≤ 1 ∧ T*M ≤ η ∧ (M*jacobian+E)*T^2/Real.pi^2 ≤ η/4 ∧
      remainder*(freq⁻¹+(freq^2)⁻¹)*T^2/Real.pi^2 ≤ η/4 := by
  intro M E
  have hY₀ := zero_le_one.trans hY
  have hYpos := zero_lt_one.trans_le hY
  have hf₀ := zero_lt_one.trans_le hf
  have hInv₀ := inv_nonneg.mpr hf₀.le
  have hInv₁ := inv_le_one_of_one_le₀ hf
  have hInvN₀ : 0 ≤ (freq⁻¹)^N := pow_nonneg hInv₀ _
  have hPow (p : ℕ) (hp : p ≤ N) : (freq⁻¹)^N ≤ (freq⁻¹)^p :=
    pow_le_pow_of_le_one hInv₀ hInv₁ hp
  have pay1 : freq*(freq⁻¹)^N ≤ freq⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (hPow 2 (by omega)) hf₀.le).trans_eq ?_
    rw [inv_pow]
    field_simp [hf₀.ne']
  have pay2 : freq^2*(freq⁻¹)^N ≤ freq⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (hPow 3 (by omega)) (sq_nonneg _)).trans_eq ?_
    rw [inv_pow]
    field_simp [hf₀.ne']
  have hT2 := pow_le_pow_left₀ hT hTPay 2
  have hY2 : Y^2 ≤ freq := scale ▸ pow_le_pow_right₀ hY (by decide : 2 ≤ 4)
  have hM : M ≤ Y^2*(freq⁻¹)^N := by
    have pair := mul_le_mul hMassPay hdPay (inv_nonneg.mpr hd.le) hY₀
    dsimp only [M]
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left pair hInvN₀).trans_eq (by ring)
  have hSmall : M ≤ 1 := calc
    _ ≤ Y^2*(freq⁻¹)^N := hM
    _ ≤ freq*(freq⁻¹)^N := mul_le_mul_of_nonneg_right hY2 hInvN₀
    _ ≤ freq⁻¹ := pay1
    _ ≤ 1 := hInv₁
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  have hE₀ : 0 ≤ E := by dsimp only [E]; positivity
  have hE : E ≤ (freq*Y^2)*(freq⁻¹)^N := by
    dsimp only [E]
    have pair : max 1 B*Cmom ≤ Y^2 := by
      rw [pow_two]
      exact mul_le_mul (max_le hY hBPay) hMomPay hMom hY₀
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pair hf₀.le) hInvN₀).trans_eq (mul_comm _ _)
  have hMassTime : T*M ≤ 2*freq⁻¹ := calc
    _ ≤ Y*(Y^2*(freq⁻¹)^N) := mul_le_mul hTPay hM hM₀ hY₀
    _ = Y^3*(freq⁻¹)^N := by ring
    _ ≤ freq*(freq⁻¹)^N := mul_le_mul_of_nonneg_right
      (scale ▸ pow_le_pow_right₀ hY (by decide : 3 ≤ 4)) hInvN₀
    _ ≤ freq⁻¹ := pay1
    _ ≤ _ := by linarith only [hInv₀]
  have hMomTime : (M*jacobian+E)*T^2 ≤ 3*freq⁻¹ := by
    have hMJ : M*jacobian*T^2 ≤ 2*freq⁻¹ := calc
      _ ≤ (Y^2*(freq⁻¹)^N)*Y*Y^2 :=
        mul_le_mul (mul_le_mul hM hJPay hJ (by positivity)) hT2 (sq_nonneg _) (by positivity)
      _ = Y^5*(freq⁻¹)^N := by ring
      _ ≤ Y^8*(freq⁻¹)^N := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hY (by decide : 5 ≤ 8)) hInvN₀
      _ = freq^2*(freq⁻¹)^N := by rw [← scale]; ring
      _ ≤ freq⁻¹ := pay2
      _ ≤ _ := by linarith only [hInv₀]
    have hET : E*T^2 ≤ freq⁻¹ := calc
      _ ≤ ((freq*Y^2)*(freq⁻¹)^N)*Y^2 := mul_le_mul hE hT2 (sq_nonneg _) (by positivity)
      _ = (freq*Y^4)*(freq⁻¹)^N := by ring
      _ ≤ _ := by rw [scale,← pow_two]; exact pay2
    rw [add_mul]
    linarith only [hMJ,hET]
  have hInv2 : (freq^2)⁻¹ ≤ freq⁻¹ := by
    apply inv_anti₀ hf₀
    simpa only [pow_one] using (pow_le_pow_right₀ hf (by decide : 1 ≤ 2))
  have hR : remainder*(freq⁻¹+(freq^2)⁻¹)*T^2 ≤ 2/Y := calc
    _ ≤ Y*(2*freq⁻¹)*Y^2 :=
      mul_le_mul (mul_le_mul hRemPay (by linarith only [hInv2]) (by positivity) hY₀)
        hT2 (sq_nonneg _) (by positivity)
    _ = 2*Y^3*freq⁻¹ := by ring
    _ = _ := by rw [← scale]; field_simp [hYpos.ne']
  have pi2 : 1 ≤ Real.pi^2 := one_le_pow₀ (by linarith only [Real.pi_gt_three])
  have p₀ : 0 ≤ (M*jacobian+E)*T^2 := by positivity
  have r₀ : 0 ≤ remainder*(freq⁻¹+(freq^2)⁻¹)*T^2 := by positivity
  refine ⟨hSmall,?_,(div_le_self p₀ pi2).trans (hMomTime.trans ?_),
    (div_le_self r₀ pi2).trans (hR.trans ?_)⟩
  · have h : 2*freq⁻¹ ≤ 12/freq := by rw [div_eq_mul_inv]; linarith only [hInv₀]
    exact hMassTime.trans (h.trans massGate)
  · rw [div_eq_mul_inv] at massGate
    linarith only [massGate]
  · simp only [div_eq_mul_inv] at remainderGate ⊢
    linarith only [remainderGate]

end ChaplyginBlowup.Acoustic
