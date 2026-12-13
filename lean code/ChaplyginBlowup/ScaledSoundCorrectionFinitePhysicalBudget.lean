import ChaplyginBlowup.ScaledSoundPhysicalDerivativeBounds
import ChaplyginBlowup.ScaledSoundCorrectionPhysicalReadout
import ChaplyginBlowup.ScaledSoundNewtonBall

/-! Convert the Newton ball estimate to the fixed physical derivative
order of the same weighted correction, for each of its two time jets. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 12500000 in
theorem exists_scaledSoundCorrection_weightedPhysicalBudget (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T freq a R G A radius : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → Real.log freq ≤ G → ∀ {b : ℕ}, q+4 ≤ b →
      let p := zero_lt_one.trans_le hf
      ∀ (w : ScaledSoundCorrectionSpace hT.le p b),
      let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le p (b+m) →L[ℝ] ScaledSoundCorrectionSpace hT.le p b :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      carlemanOrderNorm radius freq P w ≤ ENNReal.ofReal (Real.exp A) →
      ∀ (U : Fin 3 → List Space → Trace T EnergySpace)
        (_hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun l => U i l t))
        (_hUt : ∀ (i : Fin 2) l (t : Icc (0:ℝ) T), HasDerivWithinAt
          (traceExtension hT.le (U i.castSucc l)) (U i.succ l t) (Icc 0 T) t),
      U 0 [] = scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b w →
      ∀ (u : Fin 3 → Icc (0:ℝ) T → Space → AcousticFibre),
      (∀ i t, Continuous (u i t)) →
      (∀ i t, (U i [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • u i t x) →
      let bound := Real.exp (A+(q+4:ℝ)*G)
      (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) q‖ ≤ bound) ∧
      ∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
        conjugatingWeight a R x*‖orderedDerivative (l.map axis) (u i t) x‖ ≤ C*bound := by
  obtain ⟨C,hC,hPoint⟩ := exists_scaledSoundCorrection_physicalDerivativeBounds q
  refine ⟨C,hC,?_⟩
  intro T freq a R G A radius hT hf ha ha' hR hG b hqb p w P hw U hU hUt hSame u hu hRep bound
  let W := scaledSoundCorrectionOfTimeLayers hT.le p b U hU hUt
  have hW : W = w := scaledSoundCorrectionOfTimeLayers_eq_of_baseTrace hT p b U hU hUt w hSame.symm
  have hwNorm : ‖w‖ ≤ Real.exp A := norm_scaledSoundCorrection_le_of_carlemanOrderNorm hT.le p b w hw
  have hF : freq^(q+4) ≤ Real.exp ((q+4:ℝ)*G) := by
    rw [← Real.exp_log p,← Real.exp_nat_mul]
    push_cast
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hG (by positivity))
  have hB : freq^(q+4)*‖W‖ ≤ bound := by
    rw [hW]
    calc
      _ ≤ Real.exp ((q+4:ℝ)*G)*Real.exp A :=
        mul_le_mul hF hwNorm (norm_nonneg _) (Real.exp_nonneg _)
      _ = bound := by rw [← Real.exp_add,add_comm]
  refine ⟨?_,?_⟩
  · intro i
    have hMono : ‖spatialSobolevTraceSize (U i) q‖ ≤ ‖spatialSobolevTraceSize (U i) (q+2)‖ :=
      norm_spatialSobolevTraceSize_monotone (U i) (Nat.le_add_right q 2)
    exact (mul_le_mul_of_nonneg_left hMono angularFourierFactor_pos.le).trans
      ((norm_scaledSoundCorrectionOfTimeLayers_lowPhysical hT hf hqb U hU hUt i).trans hB)
  · intro i l hl t x
    exact (hPoint hT hf ha ha' hR hqb U hU hUt u hu hRep i l hl t x).trans
      (mul_le_mul_of_nonneg_left hB hC.le)

end ChaplyginBlowup.Acoustic
