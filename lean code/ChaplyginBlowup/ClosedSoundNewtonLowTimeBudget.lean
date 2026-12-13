import ChaplyginBlowup.ScaledSoundCorrectionPhysicalReadout
import ChaplyginBlowup.ScaledSoundCorrectionTimeLayers
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! The low time-rate coefficient budget follows from the current
scaled trial state and the weight conversion at fixed order. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 10000000 in
theorem exists_closedSoundNewtonLowTimeBudget
    {B : ℝ} (hB : 0 ≤ B) (bLin b : ℕ) (hb : bLin+2 ≤ b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T freq G : ℝ} (hT : 0 < T) (hf : 1 ≤ freq), 1 ≤ G → Real.log freq ≤ G →
      let p := zero_lt_one.trans_le hf
      ∀ (u : ScaledSoundCorrectionSpace hT.le p b), ‖u‖ ≤ Real.exp (B*G)+1 →
      ∀ (Z : Fin 3 → List Space → Trace T EnergySpace)
        (hZ : ∀ i m t, HasSpatialWeakDerivativesTo m (fun w => Z i w t))
        (hZt : ∀ (i : Fin 2) w (t : Icc (0:ℝ) T), HasDerivWithinAt
          (traceExtension hT.le (Z i.castSucc w)) (Z i.succ w t) (Icc 0 T) t),
      Z 0 [] = scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b u →
      ∀ (V : Fin 3 → List Space → Trace T EnergySpace),
      (∀ i j, ‖spatialSobolevTraceSize (V i) j‖ ≤
        (2:ℝ)^(2*j)*(2:ℝ)^(4*(j+1)^3)*‖spatialSobolevTraceSize (Z i) j‖) →
      ‖spatialSobolevTraceSize (V 0) (bLin+2)‖ ≤ Real.exp (C*G) ∧
      ‖spatialSobolevTraceSize (V 1) bLin‖ ≤ Real.exp (C*G) := by
  let W (j : ℕ) := (2:ℝ)^(2*j)*(2:ℝ)^(4*(j+1)^3)
  let K := max 1 (2*W b/angularFourierFactor)
  let C := B+(b:ℝ)+Real.log K+1
  have hK : 1 ≤ K := le_max_left _ _
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hC : 0 < C := by dsimp only [C]; positivity
  refine Exists.intro C (And.intro hC ?_)
  intro T freq G hT hf hG hLog p u hu Z hZ hZt hBase V hV
  have hb₁ : 1 ≤ b := by omega
  have huRead : scaledSoundCorrectionOfTimeLayers hT.le p b Z hZ hZt = u :=
    scaledSoundCorrectionOfTimeLayers_eq_of_baseTrace hT p b Z hZ hZt u hBase.symm
  obtain ⟨hZero,hRate⟩ := scaledSoundCorrectionOfTimeLayers_physicalBounds hT.le hf hb₁ Z hZ hZt
  rw [huRead] at hZero hRate
  let E := freq^b*‖u‖/angularFourierFactor
  have hMono {j : ℕ} (hj : j ≤ b) : W j ≤ W b := by
    dsimp only [W]
    exact mul_le_mul
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hj))
      (pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.succ_le_succ hj) 3)))
      (by positivity) (by positivity)
  have hCommon : W b*E ≤ Real.exp (C*G) := by
    have hG₀ : 0 ≤ G := zero_le_one.trans hG
    have hBG : 1 ≤ Real.exp (B*G) := Real.one_le_exp (mul_nonneg hB hG₀)
    have hu' : ‖u‖ ≤ 2*Real.exp (B*G) := by linarith only [hu,hBG]
    have hFreq : freq^b ≤ Real.exp ((b:ℝ)*G) := by
      rw [← Real.exp_log (zero_lt_one.trans_le hf),← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg _)
    have hK' : K ≤ Real.exp (Real.log K*G) :=
      (Real.exp_log (zero_lt_one.trans_le hK)).symm.le.trans
        (Real.exp_le_exp.mpr (le_mul_of_one_le_right hlogK hG))
    calc
      _ = (2*W b/angularFourierFactor)*(freq^b*(‖u‖/2)) := by dsimp only [E]; ring
      _ ≤ K*(Real.exp ((b:ℝ)*G)*Real.exp (B*G)) := by
        exact mul_le_mul (le_max_right _ _)
          (mul_le_mul hFreq (by linarith only [hu']) (by positivity) (Real.exp_nonneg _))
          (by positivity) (zero_le_one.trans hK)
      _ ≤ Real.exp (Real.log K*G)*(Real.exp ((b:ℝ)*G)*Real.exp (B*G)) := by gcongr
      _ = Real.exp ((B+(b:ℝ)+Real.log K)*G) := by
        rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hG₀)
  refine ⟨?_,?_⟩
  · have hN : ‖spatialSobolevTraceSize (Z 0) (bLin+2)‖ ≤ E :=
      (norm_spatialSobolevTraceSize_monotone (Z 0) hb).trans hZero
    exact (hV 0 (bLin+2)).trans
      ((mul_le_mul (hMono hb) hN (norm_nonneg _) (by dsimp only [W]; positivity)).trans hCommon)
  · have hImp : bLin ≤ b-1 := by omega
    have hN : ‖spatialSobolevTraceSize (Z 1) bLin‖ ≤ E :=
      (norm_spatialSobolevTraceSize_monotone (Z 1) hImp).trans hRate
    exact (hV 1 bLin).trans
      ((mul_le_mul (hMono (by omega)) hN (norm_nonneg _) (by dsimp only [W]; positivity)).trans hCommon)

end ChaplyginBlowup.Acoustic
