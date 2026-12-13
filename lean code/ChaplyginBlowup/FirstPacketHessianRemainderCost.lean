import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Fixed coefficients in the first packet's enthalpy Hessian error.
The estimate involves only the pre-frequency bounds. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Seed

set_option maxHeartbeats 2400000 in
theorem firstPacket_hessian_and_sound_jet_costs
    {E B M C J D F F₁ C₀ C₁ C₂ : ℝ} (hE : 1 ≤ E)
    (hB : B ∈ Icc 0 E) (hM : M ∈ Icc 0 E) (hC : C ∈ Icc 0 E) (hJ : J ∈ Icc 0 E)
    (hD : D ∈ Icc 0 E) (hF : F ∈ Icc 0 E) (hF₁ : F₁ ∈ Icc 0 E)
    (hC₀ : C₀ ∈ Icc 0 E) (hC₁ : C₁ ∈ Icc 0 E) (hC₂ : C₂ ∈ Icc 0 E) :
    let R₀ := M+J*C
    let R₁ := M+J*C*D
    let R₂ := M+J*2*C*D^2
    let G := 2*F*F
    let Rlead := F*(2*B*D+B*D^2)+G*B
    let D₀ := B*G+R₀
    let D₁ := G*B+B*F*D+R₁
    let D₂ := C₂+(B*F₁*D^2+2*Rlead)+R₂
    let Cerr := C₀*(Rlead+R₂)+D₀*D₂+2*C₁*D₁+D₁^2
    (0 ≤ Cerr ∧ Cerr ≤ 103*E^7) ∧
      C₀+D₀ ≤ 15*E^4 ∧ C₁+D₁ ≤ 15*E^4 ∧ D₂ ≤ 15*E^4 := by
  intro R₀ R₁ R₂ G Rlead D₀ D₁ D₂ Cerr
  have e₀ := zero_le_one.trans hE
  have hp {i j : ℕ} (h : i ≤ j) : E^i ≤ E^j := pow_le_pow_right₀ hE h
  have e₂ : E ≤ E^2 := by simpa only [pow_one] using (hp (by decide : 1 ≤ 2))
  have e₃ : E ≤ E^3 := by simpa only [pow_one] using (hp (by decide : 1 ≤ 3))
  have e₄ : E ≤ E^4 := by simpa only [pow_one] using (hp (by decide : 1 ≤ 4))
  obtain ⟨b₀,b₁⟩ := hB
  obtain ⟨m₀,m₁⟩ := hM
  obtain ⟨c₀,c₁⟩ := hC
  obtain ⟨j₀,j₁⟩ := hJ
  obtain ⟨d₀,d₁⟩ := hD
  obtain ⟨f₀,f₁⟩ := hF
  obtain ⟨s₀,s₁⟩ := hF₁
  obtain ⟨v₀,v₁⟩ := hC₀
  obtain ⟨w₀,w₁⟩ := hC₁
  obtain ⟨x₀,x₁⟩ := hC₂
  have r₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have r₁ : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  have r₂ : 0 ≤ R₂ := by dsimp only [R₂]; positivity
  have g₀ : 0 ≤ G := by dsimp only [G]; positivity
  have l₀ : 0 ≤ Rlead := by dsimp only [Rlead]; positivity
  have p₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have p₁ : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  have p₂ : 0 ≤ D₂ := by dsimp only [D₂]; positivity
  have rr₀ : R₀ ≤ 2*E^2 := calc
    _ ≤ E+E*E := by dsimp only [R₀]; gcongr
    _ ≤ _ := by nlinarith only [e₂]
  have rr₁ : R₁ ≤ 2*E^3 := calc
    _ ≤ E+E*E*E := by dsimp only [R₁]; gcongr
    _ ≤ _ := by nlinarith only [e₃]
  have rr₂ : R₂ ≤ 3*E^4 := calc
    _ ≤ E+E*2*E*E^2 := by dsimp only [R₂]; gcongr
    _ ≤ _ := by nlinarith only [e₄]
  have gg : G ≤ 2*E^2 := calc
    _ ≤ 2*E*E := by dsimp only [G]; gcongr
    _ = _ := by ring
  have ll : Rlead ≤ 5*E^4 := calc
    _ ≤ E*(2*E*E+E*E^2)+(2*E^2)*E := by dsimp only [Rlead]; gcongr
    _ ≤ _ := by nlinarith only [hp (by decide : 3 ≤ 4)]
  have dd₀ : D₀ ≤ 4*E^3 := calc
    _ ≤ E*(2*E^2)+2*E^2 := by dsimp only [D₀]; gcongr
    _ ≤ _ := by nlinarith only [hp (by decide : 2 ≤ 3)]
  have dd₁ : D₁ ≤ 5*E^3 := calc
    _ ≤ (2*E^2)*E+E*E*E+2*E^3 := by dsimp only [D₁]; gcongr
    _ = _ := by ring
  have dd₂ : D₂ ≤ 15*E^4 := calc
    _ ≤ E+(E*E*E^2+2*(5*E^4))+3*E^4 := by dsimp only [D₂]; gcongr
    _ ≤ _ := by nlinarith only [e₄]
  have hValue : C₀+D₀ ≤ 15*E^4 := by
    have h := add_le_add (v₁.trans e₄)
      (dd₀.trans (mul_le_mul_of_nonneg_left (hp (by decide : 3 ≤ 4)) (by norm_num)))
    linarith only [h,pow_nonneg e₀ 4]
  have hGradient : C₁+D₁ ≤ 15*E^4 := by
    have h := add_le_add (w₁.trans e₄)
      (dd₁.trans (mul_le_mul_of_nonneg_left (hp (by decide : 3 ≤ 4)) (by norm_num)))
    linarith only [h,pow_nonneg e₀ 4]
  refine ⟨⟨by dsimp only [Cerr]; positivity,?_⟩,hValue,hGradient,dd₂⟩
  calc
    _ ≤ E*(5*E^4+3*E^4)+(4*E^3)*(15*E^4)+2*E*(5*E^3)+(5*E^3)^2 := by
      dsimp only [Cerr]
      gcongr
    _ ≤ _ := by
      nlinarith only [hp (by decide : 4 ≤ 7),hp (by decide : 5 ≤ 7),hp (by decide : 6 ≤ 7)]

theorem firstPacket_hessian_remainder_cost
    {E B M C J D F F₁ C₀ C₁ C₂ : ℝ} (hE : 1 ≤ E)
    (hB : B ∈ Icc 0 E) (hM : M ∈ Icc 0 E) (hC : C ∈ Icc 0 E) (hJ : J ∈ Icc 0 E)
    (hD : D ∈ Icc 0 E) (hF : F ∈ Icc 0 E) (hF₁ : F₁ ∈ Icc 0 E)
    (hC₀ : C₀ ∈ Icc 0 E) (hC₁ : C₁ ∈ Icc 0 E) (hC₂ : C₂ ∈ Icc 0 E) :
    let R₀ := M+J*C
    let R₁ := M+J*C*D
    let R₂ := M+J*2*C*D^2
    let G := 2*F*F
    let Rlead := F*(2*B*D+B*D^2)+G*B
    let D₀ := B*G+R₀
    let D₁ := G*B+B*F*D+R₁
    let D₂ := C₂+(B*F₁*D^2+2*Rlead)+R₂
    let Cerr := C₀*(Rlead+R₂)+D₀*D₂+2*C₁*D₁+D₁^2
    0 ≤ Cerr ∧ Cerr ≤ 103*E^7 :=
  (firstPacket_hessian_and_sound_jet_costs hE hB hM hC hJ hD hF hF₁ hC₀ hC₁ hC₂).1

private theorem inverse_error_le_of_fourth_power {Y f C : ℝ}
    (hY : 1 ≤ Y) (hf : Y ^ (4 : ℕ) = f) (hC : 0 ≤ C) (hCY : C ≤ Y) :
    C * (f⁻¹ + (f ^ (2 : ℕ))⁻¹) ≤ 2 * (Y ^ (3 : ℕ))⁻¹ := by
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hY4_ge_one : 1 ≤ Y ^ (4 : ℕ) := by
    calc
      (1 : ℝ) = 1 ^ (4 : ℕ) := by ring
      _ ≤ Y ^ (4 : ℕ) := pow_le_pow_left₀ zero_le_one hY 4
  have hf_ge_one : 1 ≤ f := by
    rw [← hf]
    exact hY4_ge_one
  have hfpos : 0 < f := by
    rw [← hf]
    exact pow_pos hYpos 4
  have hf2_ge_f : f ≤ f ^ (2 : ℕ) := by
    calc
      f = f * 1 := by ring
      _ ≤ f * f := mul_le_mul_of_nonneg_left hf_ge_one hfpos.le
      _ = f ^ (2 : ℕ) := by ring
  have hinv2_le : (f ^ (2 : ℕ))⁻¹ ≤ f⁻¹ :=
    inv_anti₀ hfpos hf2_ge_f
  have hsum_le : f⁻¹ + (f ^ (2 : ℕ))⁻¹ ≤ 2 * f⁻¹ := by
    linarith [hinv2_le]
  have htwo_inv_nonneg : 0 ≤ 2 * f⁻¹ :=
    mul_nonneg (by linarith : (0 : ℝ) ≤ 2) (inv_pos.mpr hfpos).le
  have hmul_le : C * (f⁻¹ + (f ^ (2 : ℕ))⁻¹) ≤ Y * (2 * f⁻¹) := by
    calc
      C * (f⁻¹ + (f ^ (2 : ℕ))⁻¹) ≤ C * (2 * f⁻¹) :=
        mul_le_mul_of_nonneg_left hsum_le hC
      _ ≤ Y * (2 * f⁻¹) :=
        mul_le_mul_of_nonneg_right hCY htwo_inv_nonneg
  calc
    C * (f⁻¹ + (f ^ (2 : ℕ))⁻¹) ≤ Y * (2 * f⁻¹) := hmul_le
    _ = 2 * (Y ^ (3 : ℕ))⁻¹ := by
      rw [← hf]
      field_simp [hYpos.ne', pow_ne_zero 4 hYpos.ne', pow_ne_zero 3 hYpos.ne']

/-- With the frequency fixed to the fourth power of its quarter scale,
the actual finite Hessian error uses only the pre-frequency cost. -/
theorem firstPacket_hessian_remainder_at_frequency
    {U Y freq Cerr : ℝ} (hU : 1 ≤ U) (hY : 1 ≤ Y) (hf : Y^4 = freq)
    (hC : 0 ≤ Cerr) (hCerr : Cerr ≤ 103*(Real.exp U)^7)
    (hBudget : Real.exp ((7+Real.log 103)*U) ≤ Y) :
    Cerr*(freq⁻¹+(freq^2)⁻¹) ≤ 2*(Y^3)⁻¹ := by
  have hLog : Real.log (103:ℝ) ≤ Real.log 103*U :=
    le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hU
  have hCost : Cerr ≤ Real.exp ((7+Real.log 103)*U) := hCerr.trans (calc
    _ = Real.exp (Real.log 103+7*U) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 103),
        show 7*U = ((7:ℕ):ℝ)*U from rfl,Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hLog]))
  exact inverse_error_le_of_fourth_power hY hf hC (hCost.trans hBudget)

/-- Sum the physical one-sided contribution of the parent, leading wave,
finite tail and Newton error on the same first-packet time window. -/
theorem first_packet_corrected_jacobi_reserve
    {T Y freq base lead tail loss η : ℝ} (hT : 0 ≤ T) (hTY : T ≤ Y)
    (hY : 1 ≤ Y) (hFreq : Y^4 = freq)
    (hTail : 0 ≤ tail) (hTailY : tail ≤ Y) (hη : η ≤ 3/16)
    (hSmall : 8/Y ≤ η)
    (hParent : base*T^2/Real.pi^2 ≤ 1/16)
    (hLeading : lead*T^2/Real.pi^2 ≤ η/2)
    (hCorrection : loss*T^2/Real.pi^2 ≤ Y⁻¹) :
    3/4 ≤ 1-(base+lead+tail*(freq⁻¹+(freq^2)⁻¹)+loss)*T^2/Real.pi^2 := by
  have hYpos := zero_lt_one.trans_le hY
  have hPi : 1 ≤ Real.pi^2 :=
    one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 3).trans Real.pi_gt_three.le)
  have clock : T^2/Real.pi^2 ≤ Y^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    exact (pow_le_pow_left₀ hT hTY 2).trans (le_mul_of_one_le_right (sq_nonneg Y) hPi)
  have hRest : tail*(freq⁻¹+(freq^2)⁻¹)*T^2/Real.pi^2 ≤ 2/Y := calc
    _ = tail*(freq⁻¹+(freq^2)⁻¹)*(T^2/Real.pi^2) := by ring
    _ ≤ 2*(Y^3)⁻¹*Y^2 := mul_le_mul
      (inverse_error_le_of_fourth_power hY hFreq hTail hTailY) clock (by positivity) (by positivity)
    _ = _ := by field_simp [hYpos.ne']
  rw [show (base+lead+tail*(freq⁻¹+(freq^2)⁻¹)+loss)*T^2/Real.pi^2 =
    base*T^2/Real.pi^2+lead*T^2/Real.pi^2+
      tail*(freq⁻¹+(freq^2)⁻¹)*T^2/Real.pi^2+loss*T^2/Real.pi^2 by ring]
  have small : 8*Y⁻¹ ≤ η := by simpa only [div_eq_mul_inv] using hSmall
  have rest := hRest.trans_eq (div_eq_mul_inv (2:ℝ) Y)
  linarith only [hParent,hLeading,rest,hCorrection,small,hη]

end ChaplyginBlowup.Seed
