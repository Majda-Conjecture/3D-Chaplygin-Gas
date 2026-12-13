import ChaplyginBlowup.ManuscriptFixedBackgroundBudget
import ChaplyginBlowup.LagrangianChangeOfVariables

/-! Evaluate the three fixed low-order terms on the same state and
absorb their fixed constants into one physical parameter. -/

noncomputable section

open MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev

theorem exists_manuscriptNewtonResidualBudget_parameter
    {T P G B Ce : ℝ} (hP : 2 ≤ P) (hG : 1 ≤ G) (hLog : Real.log P ≤ B*G)
    (hCe : 0 ≤ Ce) (b dU dΓ de : ℕ)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (U : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (hU : ‖spatialSobolevTraceSize U (b+6)‖ ≤ P^dU)
    (hΓ : ‖residualPairSobolevTraceSize (b+3) Γ E‖ ≤ Ce*P^dΓ)
    (he : eLpNorm (momentumResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) ≤ ENNReal.ofReal (P^de)) :
    let C := 2+angularFourierFactor*(1+Ce)
    ∃ P' : ℝ, P ≤ P' ∧ Real.log P' ≤ max B (Real.log C)*G ∧
      ENNReal.ofReal (1+angularFourierFactor*‖spatialSobolevTraceSize U (b+6)‖+
        angularFourierFactor*‖residualPairSobolevTraceSize (b+3) Γ E‖)+
        eLpNorm (momentumResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) ≤
          ENNReal.ofReal (P'^(max dU (max dΓ de)+1)) := by
  intro C
  let P' := max P C
  let m := max dU (max dΓ de)
  have hP' : P ≤ P' := le_max_left _ _
  have hC : 2 ≤ C := by dsimp only [C]; linarith only [mul_nonneg angularFourierFactor_pos.le (show 0 ≤ 1+Ce by positivity)]
  have hP₀ := zero_le_two.trans hP
  have hP₁ : 1 ≤ P' := (one_le_two.trans hP).trans hP'
  have hG₀ := zero_le_one.trans hG
  have hPcap (n : ℕ) (hn : n ≤ m) : P^n ≤ P'^m :=
    (pow_le_pow_left₀ hP₀ hP' n).trans (pow_le_pow_right₀ hP₁ hn)
  have hu := hU.trans (hPcap dU (le_max_left _ _))
  have hg := hΓ.trans (mul_le_mul_of_nonneg_left
    (hPcap dΓ ((le_max_left _ _).trans (le_max_right _ _))) hCe)
  have hE := hPcap de ((le_max_right _ _).trans (le_max_right _ _))
  have hOne : 1 ≤ P'^m := one_le_pow₀ hP₁
  have hLP : Real.log P' ≤ max B (Real.log C)*G := by
    rcases le_total P C with h | h
    · rw [show P' = C from max_eq_right h]
      exact ((le_mul_of_one_le_right (Real.log_nonneg (one_le_two.trans hC)) hG)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hG₀)
    · rw [show P' = P from max_eq_left h]
      exact hLog.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG₀)
  refine ⟨P',hP',hLP,?_⟩
  let L := 1+angularFourierFactor*‖spatialSobolevTraceSize U (b+6)‖+
    angularFourierFactor*‖residualPairSobolevTraceSize (b+3) Γ E‖
  have hL : 0 ≤ L := by dsimp only [L]; have := angularFourierFactor_pos.le; positivity
  have hBound : L+P^de ≤ P'^(m+1) := by
    calc
      _ ≤ P'^m+angularFourierFactor*P'^m+angularFourierFactor*(Ce*P'^m)+P'^m :=
        add_le_add (add_le_add (add_le_add hOne (mul_le_mul_of_nonneg_left hu angularFourierFactor_pos.le))
          (mul_le_mul_of_nonneg_left hg angularFourierFactor_pos.le)) hE
      _ = C*P'^m := by dsimp only [C]; ring
      _ ≤ P'*P'^m := mul_le_mul_of_nonneg_right (le_max_right P C) (pow_nonneg (zero_le_one.trans hP₁) _)
      _ = _ := by rw [pow_succ,mul_comm]
  change ENNReal.ofReal L+_ ≤ ENNReal.ofReal (P'^(m+1))
  exact (add_le_add le_rfl he).trans (by
    rw [← ENNReal.ofReal_add hL (pow_nonneg hP₀ _)]
    exact ENNReal.ofReal_le_ofReal hBound)

end ChaplyginBlowup.Acoustic
