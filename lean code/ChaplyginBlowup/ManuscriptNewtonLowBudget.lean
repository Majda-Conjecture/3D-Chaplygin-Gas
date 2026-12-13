import ChaplyginBlowup.ManuscriptFixedBackgroundBudget
import ChaplyginBlowup.LagrangianChangeOfVariables

/-! The fixed Chapter 3 budget and the low time layer share one parameter
with the log bound required in the Newton estimates. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

theorem exists_manuscriptNewton_order_budget
    {T P₀ G B C A dLow : ℝ} (hT : 0 < T) (hP₀ : 2 ≤ P₀) (hG : 1 ≤ G)
    (hB : Real.log P₀ ≤ B*G) (hA : A ≤ Real.exp (C*G))
    (hTime : 1+T+T⁻¹ ≤ P₀^dLow) (b : ℕ)
    (V : List Space → Trace T EnergySpace)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (e : SpaceTime → Space)
    (hLow : ENNReal.ofReal (1+angularFourierFactor*‖spatialSobolevTraceSize V (b+6)‖+
      angularFourierFactor*‖residualPairSobolevTraceSize (b+3) Γ E‖)+
      eLpNorm e ⊤ (slabVolume T) ≤ ENNReal.ofReal (P₀^dLow)) :
    let a₀ := 2*(b+3)+1+⌈dLow⌉₊
    ∃ P : ℝ, P₀ ≤ P ∧ Real.log P ≤ max B C*G ∧
      A ≤ P^a₀ ∧ Real.sqrt T ≤ P^a₀ ∧
      (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) V Γ E ≤ P^a₀ := by
  intro a₀
  let P := max P₀ (Real.exp (C*G))
  have hP₀P : P₀ ≤ P := le_max_left _ _
  have hP : 2 ≤ P := hP₀.trans hP₀P
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hLog : Real.log P ≤ max B C*G := by
    have hG₀ : 0 ≤ G := zero_le_one.trans hG
    dsimp only [P]
    obtain h | h := le_total P₀ (Real.exp (C*G))
    · rw [max_eq_right h, Real.log_exp]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hG₀
    · rw [max_eq_left h]
      exact hB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG₀)
  have hOne : 1 ≤ a₀ := by dsimp only [a₀]; omega
  have hPpow : P ≤ P^a₀ := by
    simpa only [pow_one] using (pow_le_pow_right₀ hP₁ hOne)
  have hNatPower : P₀^dLow ≤ P^a₀ := by
    calc
      _ ≤ P₀^⌈dLow⌉₊ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hP₀) (Nat.le_ceil _)
      _ ≤ P^⌈dLow⌉₊ := pow_le_pow_left₀ (zero_le_two.trans hP₀) hP₀P _
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by dsimp only [a₀]; omega)
  have hTs : Real.sqrt T ≤ P^a₀ := by
    have hTime' : 1+T ≤ P₀^dLow := by linarith only [hTime, inv_nonneg.mpr hT.le]
    have hSqrt : Real.sqrt T ≤ 1+T := by
      nlinarith only [Real.sq_sqrt hT.le, sq_nonneg (Real.sqrt T-1), hT.le]
    exact hSqrt.trans (hTime'.trans hNatPower)
  let n := 1+angularFourierFactor*‖spatialSobolevTraceSize V (b+6)‖+
    angularFourierFactor*‖residualPairSobolevTraceSize (b+3) Γ E‖
  let eNorm := eLpNorm e ⊤ (slabVolume T)
  have hN : 0 ≤ n := by dsimp only [n]; positivity [angularFourierFactor_pos]
  have heBound : eNorm ≤ ENNReal.ofReal (P₀^dLow) := le_trans (by
    change eNorm ≤ ENNReal.ofReal n+eNorm
    exact le_add_of_nonneg_left bot_le) hLow
  have heFin : eNorm ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top heBound
  have hLow' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLow
  change (ENNReal.ofReal n+eNorm).toReal ≤ (ENNReal.ofReal (P₀^dLow)).toReal at hLow'
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top heFin, ENNReal.toReal_ofReal hN,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (zero_le_two.trans hP₀) _)] at hLow'
  have hSize := weightedInverse_lowSize_of_manuscript_low b hP₀ ENNReal.toReal_nonneg V Γ E hLow'
  have hFixed := weightedInverse_fixedBudget_of_lowSize (b := b) hP₀ hSize
  exact ⟨P,hP₀P,hLog,hA.trans ((le_max_right _ _).trans hPpow),hTs,
    hFixed.trans (pow_le_pow_left₀ (zero_le_two.trans hP₀) hP₀P _)⟩

end ChaplyginBlowup.Acoustic
