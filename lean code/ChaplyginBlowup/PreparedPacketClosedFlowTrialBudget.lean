import ChaplyginBlowup.PreparedPacketClosedFlowFrequencyBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The actual lifted flow and the derivative of its physical velocity
give the two exponential costs consumed by the same Newton neighborhood. -/

noncomputable section

open scoped NNReal

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_phaseFlow_prefrequencyCaps
    {T phase U : ℝ} (hT : 0 ≤ T) (hU : 1 ≤ U) (J Q C : ℝ≥0) (tail : ℕ) :
    let Y := Real.exp U
    T ≤ Y → phase ≤ Y → (J:ℝ) ≤ Y → (Q:ℝ) ≤ Y → (C:ℝ) ≤ Y → 2+(tail:ℝ) ≤ Y →
    let k := max 1 phase
    let D := Q+J*max 1 J
    let A := (2+(tail:ℝ))*(k*((D*C:ℝ≥0):ℝ))*T
    let cap := max 1 ((J:ℝ)*(1+(k*A)*Real.exp 1))
    A ≤ Real.exp (7*U) ∧ cap ≤ Real.exp (11*U) := by
  intro Y hTY hPhase hJ hQ hC hTail k D A cap
  have hY : 2 ≤ Y := by linarith only [hU,Real.add_one_le_exp U]
  have hY₁ : 1 ≤ Y := one_le_two.trans hY
  have hY₀ : 0 ≤ Y := zero_le_one.trans hY₁
  have hExp : Real.exp 1 ≤ Y := Real.exp_le_exp.mpr hU
  have hK : k ≤ Y := max_le hY₁ hPhase
  have hK₀ : 0 ≤ k := zero_le_one.trans (le_max_left _ _)
  have hD : (D:ℝ) ≤ Y^3 := by
    have hJmax : (↑(max 1 J):ℝ) ≤ Y := by
      rw [NNReal.coe_max,NNReal.coe_one]
      exact max_le hY₁ hJ
    have hJ₂ : (↑(J*max 1 J):ℝ) ≤ Y^2 := by
      rw [NNReal.coe_mul,pow_two]
      exact mul_le_mul hJ hJmax (NNReal.coe_nonneg _) hY₀
    change (Q:ℝ)+(↑(J*max 1 J):ℝ) ≤ Y^3
    have hY₂ : Y ≤ Y^2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hY₁ (show 1 ≤ (2:ℕ) by decide)
    calc
      _ ≤ Y^2+Y^2 := add_le_add (hQ.trans hY₂) hJ₂
      _ = Y^2*2 := by ring
      _ ≤ _ := by rw [pow_succ Y 2]; exact mul_le_mul_of_nonneg_left hY (sq_nonneg _)
  have hA : A ≤ Y^7 := by
    dsimp only [A]
    rw [NNReal.coe_mul]
    have hDC : (D:ℝ)*(C:ℝ) ≤ Y^3*Y := mul_le_mul hD hC C.coe_nonneg (by positivity)
    have hKDC : k*((D:ℝ)*(C:ℝ)) ≤ Y*(Y^3*Y) := mul_le_mul hK hDC (by positivity) hY₀
    have hOuter := mul_le_mul hTail hKDC (by positivity : 0 ≤ k*((D:ℝ)*(C:ℝ))) hY₀
    calc
      _ ≤ Y*(Y*(Y^3*Y))*Y := mul_le_mul hOuter hTY hT (by positivity)
      _ = _ := by ring
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hTerm : k*A*Real.exp 1 ≤ Y^9 := by
    refine (mul_le_mul (mul_le_mul hK hA hA₀ hY₀) hExp (Real.exp_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hY₉ : 1 ≤ Y^9 := one_le_pow₀ hY₁
  have hMid : 1+k*A*Real.exp 1 ≤ Y^10 := calc
    _ ≤ Y^9+Y^9 := add_le_add hY₉ hTerm
    _ = Y^9*2 := by ring
    _ ≤ _ := by rw [pow_succ Y 9]; exact mul_le_mul_of_nonneg_left hY (by positivity)
  have hCap : cap ≤ Y^11 := by
    apply max_le (one_le_pow₀ hY₁)
    refine (mul_le_mul hJ hMid (by positivity) hY₀).trans_eq ?_
    ring
  have hPow (n : ℕ) : Y^n = Real.exp ((n:ℝ)*U) := (Real.exp_nat_mul U n).symm
  rw [hPow] at hA hCap
  exact ⟨hA,hCap⟩

theorem preparedPacket_phaseFlow_trialBudget_of_log_threshold
    {freq T phase U Ξ B : ℝ} (hf : 1 ≤ freq) (hT : 0 ≤ T) (hPhase : 0 ≤ phase)
    (hB : 0 ≤ B) (J D C H : ℝ≥0) (tail : ℕ) :
    let G := 1+Real.log freq
    let k := max 1 phase
    let A := (2+(tail:ℝ))*(k*((D*C:ℝ≥0):ℝ))*T
    let rate := k*(2*freq⁻¹*((D*C:ℝ≥0):ℝ)+(tail:ℝ)*(freq⁻¹)^2*((D*C:ℝ≥0):ℝ))
    let F := max 1 (J*Real.toNNReal (1+(freq*k)*(rate*T)*Real.exp 1))
    let cap := max 1 ((J:ℝ)*(1+(k*A)*Real.exp 1))
    U*Ξ ≤ Real.log freq → A ≤ Real.exp (U*Ξ) → cap ≤ Real.exp (U*Ξ) → T ≤ Real.exp (U*Ξ) →
    (H:ℝ) ≤ Real.exp (B*G) →
    rate*T ≤ 1 ∧ (F:ℝ) ≤ Real.exp ((B+5)*G) ∧ T*(H:ℝ)*(F:ℝ)^4 ≤ Real.exp ((B+5)*G) := by
  intro G k A rate F cap hGate hA hCap hTcap hH
  have hOne := zero_lt_one.trans_le hf
  have hG : 1 ≤ G := le_add_of_nonneg_right (Real.log_nonneg hf)
  have hLog : Real.log freq ≤ G := le_add_of_nonneg_left zero_le_one
  have hFreq : Real.exp (U*Ξ) ≤ freq :=
    (Real.exp_le_exp.mpr hGate).trans_eq (Real.exp_log hOne)
  obtain ⟨hRate,hFlow,hNorm⟩ := preparedPacket_phaseFlow_costs_before_frequency
    hf hT hPhase J D C H tail (hA.trans hFreq)
  have hY : freq ≤ Real.exp G := ((Real.exp_log hOne).symm.le).trans (Real.exp_le_exp.mpr hLog)
  have hFin : (F:ℝ) ≤ Real.exp G := hFlow.trans (hCap.trans (hFreq.trans hY))
  refine ⟨hRate,hFin.trans (Real.exp_le_exp.mpr ?_),?_⟩
  · exact le_mul_of_one_le_left (zero_le_one.trans hG) (by linarith only [hB])
  · calc
      _ ≤ T*(H:ℝ)*cap^4 := hNorm
      _ ≤ Real.exp G*Real.exp (B*G)*(Real.exp G)^4 :=
        mul_le_mul (mul_le_mul (hTcap.trans (hFreq.trans hY)) hH H.coe_nonneg (Real.exp_nonneg _))
          (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (hCap.trans (hFreq.trans hY)) 4)
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]; congr 1; norm_num; ring

end ChaplyginBlowup.Acoustic
