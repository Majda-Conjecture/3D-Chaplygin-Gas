import ChaplyginBlowup.PreparedPacketGraphsFromCompletedPrefix

/-! Separate the common coefficient exponent and finite constants in the
closed phase graph from the exponent of its derivative order. -/

noncomputable section

open ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open Sobolev (angularFourierFactor angularFourierFactor_pos)

private theorem max_derivativeExponent_le {A U : ℝ} (hU : 1 ≤ U) (hA : A ≤ U) : max A 33 ≤ 33*U := by
  apply max_le
  · exact hA.trans (le_mul_of_one_le_left (zero_le_one.trans hU) (by norm_num))
  · exact le_mul_of_one_le_right (by norm_num) hU

theorem preparedPacketPhaseGraph_derivativeExponent_le {A UA : ℝ} (hUA : 1 ≤ UA) (hA : A ≤ UA) :
    (2:ℝ)^15*((2:ℝ)^15*(max A 33+(1+max A 33))) ≤ (2:ℝ)^30*67*UA := by
  have hM := max_derivativeExponent_le hUA hA
  have h : max A 33+(1+max A 33) ≤ 67*UA := by linarith only [hM,hUA]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^15))
    (by positivity : 0 ≤ (2:ℝ)^15)).trans_eq (by ring)

set_option maxHeartbeats 18500000 in
theorem preparedPacketPhaseGraph_orderCap_le_exp (b : ℕ) :
    ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ {A r C H G D U : ℝ},
      1 ≤ U → A ≤ U → 0 ≤ r → 0 ≤ C → 0 ≤ H → 0 ≤ G → 0 ≤ D →
      r ≤ Real.exp U → C ≤ Real.exp U → H ≤ Real.exp U → G ≤ Real.exp U → D ≤ Real.exp U →
      preparedPacketPhaseGraphOrderCap A r C H G D b ≤ Real.exp (Cb*U) := by
  let p : ℝ := 2*Real.pi
  let S := angularFourierFactor*Real.sqrt (2/p+2*p)
  let M := 1+9*‖(lsmul ℝ ℝ : ℝ →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)‖
  let B := (2:ℝ)^15*67
  let Lφ := |Angle.phaseTraceShiftConstant| * 34 * (3:ℝ)^16
  let F := 5184*S*M^2*(784:ℝ)^b*(b.factorial:ℝ)^2
  let L₁ := 3+B
  let L₂ := 6+Lφ+B+(b:ℝ)*L₁+(2:ℝ)^15*B*(b:ℝ)^16
  let Cb := (784:ℝ)+F+L₁+L₂
  have hS : 0 ≤ S := mul_nonneg angularFourierFactor_pos.le (Real.sqrt_nonneg _)
  have hM : 1 ≤ M := by dsimp only [M]; exact le_add_of_nonneg_right (by positivity)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hL₁ : 0 ≤ L₁ := by dsimp only [L₁,B]; positivity
  have hL₂ : 0 ≤ L₂ := by dsimp only [L₂,Lφ,B]; positivity
  refine ⟨Cb,by dsimp only [Cb]; linarith only [hF,hL₁,hL₂],?_⟩
  intro A r C H G D U hU hA hr hC hH hG hD capr capC capH capG capD
  let Y := Real.exp U
  have hY : 1 ≤ Y := Real.one_le_exp (zero_le_one.trans hU)
  have hY₀ := zero_le_one.trans hY
  let A₀ := max A 33
  let A₂ := (2:ℝ)^15*(A₀+(1+A₀))
  have hA₂ : A₂ ≤ B*U := by
    have h := max_derivativeExponent_le hU hA
    change A₀ ≤ 33*U at h
    dsimp only [A₂,B]
    have h' : A₀+(1+A₀) ≤ 67*U := by linarith only [h,hU]
    exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (2:ℝ)^15)).trans_eq (by ring)
  have hA₀ : 0 ≤ A₀ := by exact (show (0:ℝ)≤33 by norm_num).trans (le_max_right _ _)
  have hPhase : Angle.phaseTraceShiftConstant*(1+A₀)*(3:ℝ)^16 ≤ Lφ*U := by
    have hφ := le_abs_self Angle.phaseTraceShiftConstant
    have h1A : 1+A₀ ≤ 34*U := by linarith only [max_derivativeExponent_le hU hA,hU]
    calc
      _ ≤ |Angle.phaseTraceShiftConstant| * (34*U)*(3:ℝ)^16 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hφ h1A (by positivity) (abs_nonneg _)) (by positivity)
      _ = _ := by dsimp only [Lφ]; ring
  let r₀ := 6*r
  have hr₀ : 0 ≤ r₀ := mul_nonneg (by norm_num) hr
  let R₁ := 4*r₀
  let L := max 1 (G*(D*(4*R₁)+2)*Real.exp A₂)
  have hLin : D*(4*R₁)+2 ≤ 98*Y^2 := by
    have hprod : D*(4*R₁) ≤ 96*Y^2 := by
      dsimp only [R₁,r₀]
      calc
        _ ≤ Y*(4*(4*(6*Y))) := by gcongr
        _ = _ := by ring
    have hY₂ := one_le_pow₀ hY (n := 2)
    linarith only [hprod,hY₂]
  have hL : 8*L ≤ 784*Real.exp (L₁*U) := by
    have hEXP := Real.exp_le_exp.mpr hA₂
    have hExp3 : Real.exp (3*U) = (Real.exp U)^3 := by
      exact_mod_cast Real.exp_nat_mul U 3
    have hBase : G*(D*(4*R₁)+2)*Real.exp A₂ ≤ 98*Real.exp (L₁*U) := by
      calc
        _ ≤ Y*(98*Y^2)*Real.exp (B*U) := by gcongr
        _ = _ := by
          dsimp only [Y,L₁]
          rw [add_mul,Real.exp_add,hExp3]
          ring
    have hOne : 1 ≤ 98*Real.exp (L₁*U) := by
      have h := Real.one_le_exp (mul_nonneg hL₁ (zero_le_one.trans hU))
      linarith only [h]
    exact (mul_le_mul_of_nonneg_left (max_le hOne hBase) (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)
  let I (q : ℕ) := 1+3*((q:ℝ)+1)*‖(lsmul ℝ ℝ : ℝ →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)‖*C
  have hI (q : ℕ) (hq : q ≤ 2) : I q ≤ M*Y := by
    have hq' : (q:ℝ) ≤ 2 := by exact_mod_cast hq
    calc
      _ ≤ Y+9*‖(lsmul ℝ ℝ : ℝ →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)‖*Y := by
        dsimp only [I]
        have h₀ : 3*((q:ℝ)+1) ≤ 9 := by linarith only [hq']
        exact add_le_add hY (mul_le_mul (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)) capC hC (by positivity))
      _ = _ := by dsimp only [M]; ring
  let H₁ (q o : ℕ) := I q^q*(3*H)*r₀^(q+o)*Real.exp (Angle.phaseTraceShiftConstant*(1+A₀)*(1+((q+o:ℕ):ℝ))^16)
  let C₂ (q o : ℕ) := angularFourierFactor*(Real.sqrt (2/p+2*p)*(H₁ q o*R₁*Real.exp A₂))
  have hL₀ : 0 ≤ 8*L := mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))
  have hC₂₀ (q o : ℕ) : 0 ≤ C₂ q o := by
    dsimp only [C₂,H₁,R₁,r₀,I]
    positivity [angularFourierFactor_pos]
  have hC₂ (q o : ℕ) (hq : q ≤ 2) (ho : q+o = 2) :
      C₂ q o ≤ (2592*S*M^2)*Real.exp ((6+Lφ+B)*U) := by
    have hExp := Real.exp_le_exp.mpr hPhase
    have hIq : I q^q ≤ (M*Y)^2 :=
      (pow_le_pow_left₀ (by dsimp only [I]; positivity) (hI q hq) _).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hM hY) hq)
    have hR₁ : R₁ ≤ 24*Y := by dsimp only [R₁,r₀]; linarith only [capr]
    have hR₂ : r₀^2 ≤ (6*Y)^2 := pow_le_pow_left₀ hr₀
      (mul_le_mul_of_nonneg_left capr (by norm_num)) 2
    have hH₁ : H₁ q o ≤ (M*Y)^2*(3*Y)*(6*Y)^2*Real.exp (Lφ*U) := by
      dsimp only [H₁]
      rw [ho]
      have hE : Real.exp (Angle.phaseTraceShiftConstant*(1+A₀)*(1+((2:ℕ):ℝ))^16) ≤ Real.exp (Lφ*U) := by
        convert hExp using 1 <;> norm_num
      gcongr <;> positivity
    calc
      _ ≤ S*((M*Y)^2*(3*Y)*(6*Y)^2*Real.exp (Lφ*U)*(24*Y)*Real.exp (B*U)) := by
        change angularFourierFactor*(Real.sqrt (2/p+2*p)*(H₁ q o*R₁*Real.exp A₂)) ≤ _
        rw [← mul_assoc angularFourierFactor]
        gcongr <;> positivity
      _ = _ := by
        dsimp only [Y]
        have hExp6 : Real.exp (6*U) = (Real.exp U)^6 := by
          exact_mod_cast Real.exp_nat_mul U 6
        simp only [add_mul,Real.exp_add,hExp6]
        ring
  have hS₂ : C₂ 2 0+C₂ 1 1 ≤ 5184*S*M^2*Real.exp ((6+Lφ+B)*U) :=
    (add_le_add (hC₂ 2 0 (by decide) (by decide)) (hC₂ 1 1 (by decide) (by decide))).trans_eq (by ring)
  have hAder : (2:ℝ)^15*A₂ ≤ (2:ℝ)^15*B*U := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hA₂ (by norm_num : (0:ℝ) ≤ 2^15)
  have hB₂ : (C₂ 2 0+C₂ 1 1)*(8*L)^b*(b.factorial:ℝ)^2*
      Real.exp (((2:ℝ)^15*A₂)*(b:ℝ)^16) ≤ F*Real.exp (L₂*U) := by
    calc
      _ ≤ (5184*S*M^2*Real.exp ((6+Lφ+B)*U))*(784*Real.exp (L₁*U))^b*(b.factorial:ℝ)^2*
          Real.exp (((2:ℝ)^15*B*U)*(b:ℝ)^16) := by gcongr <;> positivity [hC₂₀ 2 0,hC₂₀ 1 1]
      _ = _ := by
        dsimp only [F]
        rw [mul_pow,← Real.exp_nat_mul]
        have hArg : L₂*U = (6+Lφ+B)*U+(b:ℝ)*(L₁*U)+((2:ℝ)^15*B*U)*(b:ℝ)^16 := by
          dsimp only [L₂]
          ring
        rw [hArg,Real.exp_add,Real.exp_add]
        ring
  change max (8*L) ((C₂ 2 0+C₂ 1 1)*(8*L)^b*(b.factorial:ℝ)^2*
    Real.exp (((2:ℝ)^15*A₂)*(b:ℝ)^16)) ≤ _
  have pay {c V : ℝ} (hc : 0 ≤ c) (h : c+V ≤ Cb) : c*Real.exp (V*U) ≤ Real.exp (Cb*U) := by
    have hc₀ : c ≤ Real.exp (c*U) := by
      have hcu : c ≤ c*U := le_mul_of_one_le_right hc hU
      linarith only [Real.add_one_le_exp (c*U),hcu]
    refine (mul_le_mul_of_nonneg_right hc₀ (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add,← add_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (zero_le_one.trans hU))
  exact max_le (hL.trans (pay (by norm_num) (by dsimp only [Cb]; linarith only [hF,hL₂])))
    (hB₂.trans (pay hF (by dsimp only [Cb]; linarith only [hL₁])))

end ChaplyginBlowup.Acoustic
