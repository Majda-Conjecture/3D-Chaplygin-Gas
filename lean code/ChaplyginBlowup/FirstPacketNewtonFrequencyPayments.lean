import ChaplyginBlowup.OuterMachQuarterFrequency

/-! Section 5.3 uses the new packet's logarithm for the Newton bound.
The older seed's logarithm has already been used to bound the parent;
the quarter power of the new frequency pays those costs and the radius. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

open Acoustic

private theorem quarter_root_and_weight_le_exp {B G f y : ℝ}
    (hB : 1 ≤ B) (hG : 1 ≤ G) (hLog : Real.log f ≤ G)
    (hy : 1 ≤ y) (hyf : y^4 = f) (hSmall : 8/y ≤ (1:ℝ)/16) :
    y ≤ Real.exp (B*G) ∧
      1+((5:ℝ)/4-1)⁻¹+(1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ) ≤ Real.exp (B*G) := by
  have hypos := zero_lt_one.trans_le hy
  have h128 : (128:ℝ) ≤ y := by
    have h := (div_le_iff₀ hypos).mp hSmall
    linarith only [h]
  have hyf₁ : y ≤ f := by
    rw [← hyf]
    simpa only [pow_one] using pow_le_pow_right₀ hy (by decide : 1 ≤ (4:ℕ))
  have hfpos := hypos.trans_le hyf₁
  have hyexp : y ≤ Real.exp (B*G) := calc
    _ ≤ f := hyf₁
    _ = Real.exp (Real.log f) := (Real.exp_log hfpos).symm
    _ ≤ Real.exp G := Real.exp_le_exp.mpr hLog
    _ ≤ Real.exp (B*G) :=
      Real.exp_le_exp.mpr (le_mul_of_one_le_left (zero_le_one.trans hG) hB)
  have hroot : ((5:ℝ)/4)^(1/4:ℝ) ≤ 2 := calc
    _ ≤ ((2:ℝ)^(4:ℕ))^(1/4:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
  have hweight : 1+((5:ℝ)/4-1)⁻¹+(1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ) ≤ 7 := by
    rw [show (1+(4*((5:ℝ)/4)-1)⁻¹) = 5/4 by norm_num,
      show ((5:ℝ)/4-1)⁻¹ = 4 by norm_num]
    linarith only [hroot]
  exact ⟨hyexp,hweight.trans ((by norm_num : (7:ℝ) ≤ 128).trans (h128.trans hyexp))⟩


private theorem radius_and_time_payments {P Pold Rprev T y : ℝ}
    (hP : 2 ≤ P) (hOld : 1 ≤ Pold) (hOldP : Pold ≤ P)
    (hTime : 0 < T) (hTimeCap : 1+T+T⁻¹ ≤ Pold)
    (hRadius : Rprev ≤ Pold^45) (hPow : P^276 ≤ y) :
    P ≤ y ∧ T ≤ P ∧ T⁻¹ ≤ y ∧ Rprev ≤ P^276 ∧ max Rprev (Pold^45) ≤ P^276 := by
  have hP1 : (1:ℝ) ≤ P := one_le_two.trans hP
  have hPold0 : (0:ℝ) ≤ Pold := zero_le_one.trans hOld
  have hPpow : P ≤ P ^ 276 := by
    simpa using
      (pow_le_pow_right₀ hP1 (show (1 : ℕ) ≤ 276 by norm_num))
  have hPy : P ≤ y := le_trans hPpow hPow
  have hTinv_pos : 0 < T⁻¹ := inv_pos.mpr hTime
  have hTlePold : T ≤ Pold := by linarith only [hTimeCap,hTinv_pos]
  have hTleP : T ≤ P := le_trans hTlePold hOldP
  have hTinvLePold : T⁻¹ ≤ Pold := by linarith only [hTimeCap,hTime]
  have hTinvy : T⁻¹ ≤ y := le_trans (le_trans hTinvLePold hOldP) hPy
  have hPold45P45 : Pold ^ 45 ≤ P ^ 45 :=
    pow_le_pow_left₀ hPold0 hOldP 45
  have hP45P276 : P ^ 45 ≤ P ^ 276 :=
    pow_le_pow_right₀ hP1 (show (45 : ℕ) ≤ 276 by norm_num)
  have hPold45P276 : Pold ^ 45 ≤ P ^ 276 := le_trans hPold45P45 hP45P276
  have hRprev : Rprev ≤ P ^ 276 := le_trans hRadius hPold45P276
  exact ⟨hPy, hTleP, hTinvy, hRprev, max_le hRprev hPold45P276⟩

set_option maxRecDepth 2500 in
theorem eventually_first_packet_newton_frequency_payments
    {D B E ε : ℝ} (hD : 0 < D) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/D)
      let z := X^(1/4:ℝ)
      let f := outerLayerFrequency z 0
      let G := 1+Real.log f
      let Y := Real.exp (B*G)
      let Q := Real.exp (z^(3/2:ℝ)/4)
      0 < μ ∧ 1 ≤ f ∧ 1 ≤ G ∧ Real.log f ≤ G ∧
        1 ≤ Q ∧ Q^4 = f ∧ μ⁻¹ ≤ Q ∧ 12/f ≤ (1:ℝ)/16 ∧ 8/Q ≤ (1:ℝ)/16 ∧
        Real.exp (276*(2*E+2)*z) ≤ Q ∧ ε⁻¹ ≤ Y ∧ Q ≤ Y ∧
        1+((5:ℝ)/4-1)⁻¹+(1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ) ≤ Y ∧
        ∀ {P Pparent Rprev T : ℝ},
          2 ≤ P → 1 ≤ Pparent → Pparent ≤ P →
          0 < T → 1+T+T⁻¹ ≤ Pparent → Rprev ≤ Pparent^45 → P^276 ≤ Q →
          P ≤ Q ∧ T ≤ P ∧ T ≤ Q ∧ T⁻¹ ≤ Y ∧
            Rprev ≤ P^276 ∧ max Rprev (Pparent^45) ≤ P^276 ∧ P^276 ≤ Y := by
  let M : ℝ := 1+ε⁻¹
  let C : ℝ := max (276*(2*E+2)) (Real.log M)
  have hM : 1 ≤ M := le_add_of_nonneg_right (inv_nonneg.mpr hε.le)
  have hUnit : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,hUnit,
    eventually_outer_quarter_frequency_pays_mach_and_fixed_cost hD
      (show (0:ℝ) < 1/16 by norm_num) C] with μ hμ hμ₁ costs
  intro X z f G Y Q
  have hμ₀ : 0 < μ := hμ
  have hX : 1 ≤ X := by
    dsimp only [X]
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hμ₀ hμ₁
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ) ≤ 0) hD.le)
  have hz : 1 ≤ z := Real.one_le_rpow hX (by norm_num)
  obtain ⟨hmach,hQ,hf,hmass,herror,hCost⟩ := costs 0
  have hF : 1 ≤ f := (show (1:ℝ) ≤ Q^4 from one_le_pow₀ hQ).trans_eq hf
  have hG : 1 ≤ G := le_add_of_nonneg_right (Real.log_nonneg hF)
  have hg : Real.log f ≤ G := le_add_of_nonneg_left zero_le_one
  obtain ⟨hQY,hWeight⟩ := quarter_root_and_weight_le_exp hB hG hg hQ hf herror
  have flowPay : Real.exp (276*(2*E+2)*z) ≤ Q := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (zero_le_one.trans hz))).trans hCost
  have hεQ : ε⁻¹ ≤ Q := calc
    ε⁻¹ ≤ M := le_add_of_nonneg_left zero_le_one
    _ = Real.exp (Real.log M) := (Real.exp_log (zero_lt_one.trans_le hM)).symm
    _ ≤ Real.exp (Real.log M*z) :=
      Real.exp_le_exp.mpr (le_mul_of_one_le_right (Real.log_nonneg hM) hz)
    _ ≤ Real.exp (C*z) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hz))
    _ ≤ Q := hCost
  refine ⟨hμ₀,hF,hG,hg,hQ,hf,hmach,hmass,herror,flowPay,hεQ.trans hQY,hQY,hWeight,?_⟩
  intro P Pparent Rprev T hP hParent hParentP hT hClock hR hPow
  obtain ⟨hPQ,hTP,hTQ,hPrev,hMean⟩ := radius_and_time_payments hP hParent hParentP hT hClock hR hPow
  exact ⟨hPQ,hTP,hTP.trans hPQ,hTQ.trans hQY,hPrev,hMean,hPow.trans hQY⟩

end ChaplyginBlowup.Seed
