import ChaplyginBlowup.OuterSeedTrialExponentialBudget

/-! One trial exponent pays the strict reserves for the original lower
and upper sound bounds on the entire closed time window. -/

noncomputable section
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 9500000 in
theorem exists_preparedPacket_trial_exponent_of_sound_bounds {Cjet B : ℝ}
    (hCjet : 0 ≤ Cjet) (hB : 0 ≤ B) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ {freq G γ T K F Bflow R W e η ε M Q d D : ℝ},
      1 ≤ freq → 1 ≤ G → Real.log freq ≤ G → γ₀ ≤ γ →
      0 ≤ T → 0 ≤ K → 0 ≤ F → 0 ≤ Bflow → 0 ≤ R → 0 ≤ W →
      0 < e → 0 < η → 0 < ε → 0 < d → 0 ≤ D →
      T ≤ Real.exp (B*G) → K ≤ Real.exp (B*G) → F ≤ Real.exp (B*G) →
      Bflow ≤ Real.exp (B*G) → R ≤ Real.exp (B*G) → W ≤ Real.exp (B*G) →
      e⁻¹ ≤ Real.exp (B*G) → η⁻¹ ≤ Real.exp (B*G) → ε⁻¹ ≤ Real.exp (B*G) →
      d⁻¹ ≤ Real.exp (B*G) → D ≤ Real.exp (B*G) →
      T*M ≤ η → Q*T^2/Real.pi^2 ≤ 1-3*η →
      let δ := Cjet*(freq^6*Real.exp (-γ*G))
      let H := 3+(1+D+K)/d+K*(1+D)/d^2
      let Δ := (H*(K+1)+4*K+D+2)*δ
      0 ≤ δ ∧ δ ≤ 1 ∧ δ ≤ e ∧ H*δ ≤ 1 ∧
      T*(M+H*δ) ≤ 3*η/2 ∧
      (Q+Δ)*T^2/Real.pi^2 ≤ (1-η)*(1-3*η/2) ∧
      ((2+H)*δ)*(R*W) ≤ ε/8 ∧ T*(F^2*(Bflow+1)*δ) ≤ 1 := by
  obtain ⟨γ₀,hγ₀,pay⟩ := Seed.exists_trial_ball_exponent_for_physical_cost (C := 200*Cjet) (B := 8*B)
    (by positivity) zero_lt_one
  refine ⟨γ₀,hγ₀,?_⟩
  intro freq G γ T K F Bflow R W e η ε M Q d D hf hG hLog hγ hT hK hF hBf hR hW he hη hε hd hD
    capT capK capF capBf capR capW capE capEta capEps capd capD oldMass oldCurve δ H Δ
  let Y := Real.exp (B*G)
  have hY : 1 ≤ Y := Real.one_le_exp (mul_nonneg hB (zero_le_one.trans hG))
  have Y₀ := zero_le_one.trans hY
  have δ₀ : 0 ≤ δ := by dsimp only [δ]; positivity
  have y8 : Y^8 = Real.exp ((8*B)*G) := by
    change (Real.exp (B*G))^8 = _
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have paid : δ*(200*Y^8) ≤ 1 := by
    have h := pay hf hG hLog hγ (pow_nonneg Y₀ 8) y8.le
    exact (le_of_eq (by dsimp only [δ]; ring)).trans h
  have payment {cost : ℝ} (h : cost ≤ 200*Y^8) : δ*cost ≤ 1 :=
    (mul_le_mul_of_nonneg_left h δ₀).trans paid
  have pad {k : ℕ} {A : ℝ} (hk : k ≤ 8) (hA : 0 ≤ A) (hA' : A ≤ 200) : A*Y^k ≤ 200*Y^8 :=
    mul_le_mul hA' (pow_le_pow_right₀ hY hk) (pow_nonneg Y₀ _) (hA.trans hA')
  have hCapY : Y ≤ 200*Y^8 := by simpa only [one_mul,pow_one] using pad (k := 1) (by decide) zero_le_one (by norm_num)
  have dOne : δ ≤ 1 := by simpa only [mul_one] using payment (hY.trans hCapY)
  have dState : δ ≤ e := by
    simpa only [div_eq_mul_inv,one_mul,inv_inv] using
      (le_div_iff₀ (inv_pos.mpr he)).mpr (payment (capE.trans hCapY))
  have hdi : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  have H₀ : 0 ≤ H := by dsimp only [H]; positivity
  have hY₂ : Y^2 ≤ Y^4 := pow_le_pow_right₀ hY (by decide)
  have hY₄ : 1 ≤ Y^4 := one_le_pow₀ hY
  have hY₅ : Y ≤ Y^5 := by simpa only [pow_one] using pow_le_pow_right₀ hY (by decide : 1 ≤ 5)
  have hY₅one : 1 ≤ Y^5 := one_le_pow₀ hY
  have hH : H ≤ 10*Y^4 := by
    have h₁ : 1+D+K ≤ 3*Y := by linarith only [hY,capD,capK]
    have h₂ : 1+D ≤ 2*Y := by linarith only [hY,capD]
    have q₁ := mul_le_mul h₁ capd hdi (show 0 ≤ 3*Y by positivity)
    have q₂ := mul_le_mul (mul_le_mul capK h₂ (by positivity) Y₀)
      (pow_le_pow_left₀ hdi capd 2) (sq_nonneg _) (show 0 ≤ Y*(2*Y) by positivity)
    dsimp only [H]
    rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
    change (1+D+K)*d⁻¹ ≤ 3*Y*Y at q₁
    change K*(1+D)*(d⁻¹)^2 ≤ Y*(2*Y)*Y^2 at q₂
    nlinarith only [q₁,q₂,hY₂,hY₄]
  have hΔcoef : H*(K+1)+4*K+D+2 ≤ 32*Y^5 := calc
    _ ≤ (10*Y^4)*(2*Y)+4*Y+Y+2 :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul hH (by linarith only [capK,hY]) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left capK (by norm_num))) capD) le_rfl
    _ ≤ _ := by nlinarith only [hY₅,hY₅one]
  have dMass : H*δ ≤ 1 := by
    rw [mul_comm]
    apply payment (hH.trans ?_)
    exact pad (k := 4) (by decide) (by norm_num : (0:ℝ) ≤ 10) (by norm_num)
  have dIntegral : T*(H*δ) ≤ η/2 := by
    have cost : 2*T*H*η⁻¹ ≤ 200*Y^8 := calc
      _ ≤ 2*Y*(10*Y^4)*Y :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left capT (by norm_num)) hH H₀ (by positivity))
          capEta (inv_nonneg.mpr hη.le) (by positivity)
      _ = 20*Y^6 := by ring
      _ ≤ _ := pad (by decide) (by norm_num) (by norm_num)
    have h := mul_le_mul_of_nonneg_right (payment cost) hη.le
    rw [show δ*(2*T*H*η⁻¹)*η = 2*(T*(H*δ)) by field_simp [hη.ne'],one_mul] at h
    linarith only [h]
  have dCurve : Δ*T^2/Real.pi^2 ≤ η/2 := by
    have pi2 : 1 ≤ Real.pi^2 := one_le_pow₀ (by linarith only [Real.pi_gt_three])
    let V := H*(K+1)+4*K+D+2
    have V₀ : 0 ≤ V := by dsimp only [V]; positivity
    have cost : 2*(V*T^2/Real.pi^2)*η⁻¹ ≤ 200*Y^8 := calc
      _ ≤ 2*(V*T^2)*η⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_self (by positivity) pi2)
          (by norm_num)) (inv_nonneg.mpr hη.le)
      _ ≤ 2*((32*Y^5)*Y^2)*Y :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul hΔcoef (pow_le_pow_left₀ hT capT 2) (sq_nonneg _) (by positivity))
          (by norm_num)) capEta (inv_nonneg.mpr hη.le) (by positivity)
      _ = 64*Y^8 := by ring
      _ ≤ _ := pad (by decide) (by norm_num) (by norm_num)
    have h := mul_le_mul_of_nonneg_right (payment cost) hη.le
    have eq : δ*(2*(V*T^2/Real.pi^2)*η⁻¹)*η = 2*(Δ*T^2/Real.pi^2) := by
      dsimp only [V,Δ]
      field_simp [hη.ne',Real.pi_ne_zero]
    rw [eq,one_mul] at h
    linarith only [h]
  have dRadial : ((2+H)*δ)*(R*W) ≤ ε/8 := by
    have cost : 8*(2+H)*(R*W)*ε⁻¹ ≤ 200*Y^8 := calc
      _ ≤ 8*(12*Y^4)*(Y*Y)*Y :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hH,hY₄]) (by norm_num))
          (mul_le_mul capR capW hW Y₀) (by positivity) (by positivity))
          capEps (inv_nonneg.mpr hε.le) (by positivity)
      _ = 96*Y^7 := by ring
      _ ≤ _ := pad (by decide) (by norm_num) (by norm_num)
    have h := mul_le_mul_of_nonneg_right (payment cost) hε.le
    rw [show δ*(8*(2+H)*(R*W)*ε⁻¹)*ε = 8*(((2+H)*δ)*(R*W)) by field_simp [hε.ne'],one_mul] at h
    linarith only [h]
  have flowCost : T*(F^2*(Bflow+1)) ≤ 200*Y^8 := calc
    _ ≤ Y*(Y^2*(2*Y)) :=
      mul_le_mul capT (mul_le_mul (pow_le_pow_left₀ hF capF 2) (by linarith only [capBf,hY])
        (by positivity) (sq_nonneg _)) (by positivity) Y₀
    _ = 2*Y^4 := by ring
    _ ≤ _ := pad (by decide) (by norm_num) (by norm_num)
  refine ⟨δ₀,dOne,dState,dMass,?_,?_,dRadial,?_⟩
  · rw [mul_add]
    linarith only [oldMass,dIntegral]
  · rw [add_mul,add_div]
    nlinarith only [oldCurve,dCurve,sq_nonneg η]
  · exact (le_of_eq (by ring : T*(F^2*(Bflow+1)*δ) = δ*(T*(F^2*(Bflow+1))))).trans (payment flowCost)

end ChaplyginBlowup.Acoustic
