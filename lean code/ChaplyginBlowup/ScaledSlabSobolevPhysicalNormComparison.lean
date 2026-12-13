import ChaplyginBlowup.ScaledSlabSobolevTraceNorm
import ChaplyginBlowup.ScaledSpatialJetUnitFrequencyNorm
import ChaplyginBlowup.ScaledSpatialJetFrequencyComparison

/-! Every time layer of a physical scaled graph has the same total
conversion cost: the spatial and time powers add up to the graph order. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 17000000 in
theorem norm_physicalTimeLayer_le_scaledSlabSobolevOfPhysicalTraces
    {T freq : ℝ} (hT : 0 ≤ T) (hf : 1 ≤ freq) (q j : ℕ)
    (U : Fin (q+1) → List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ (i : Fin (q+1)) m t, HasSpatialWeakDerivativesTo m (fun w => U i w t))
    (hD : ∀ (i : Fin q) w (t : Icc (0:ℝ) T), w.length ≤ j-i.succ.val →
      HasDerivWithinAt (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t)
    (i : Fin (q+1)) (hi : i.val ≤ j) :
    angularFourierFactor*‖spatialSobolevTraceSize (U i) (j-i.val)‖ ≤
      freq^j*‖scaledSlabSobolevOfPhysicalTraces hT (zero_lt_one.trans_le hf) q j U hU hD‖ := by
  let hp := zero_lt_one.trans_le hf
  let H := scaledSlabSobolevOfPhysicalTraces hT hp q j U hU hD
  have hH := (norm_scaledSlabSobolevOfPhysicalTraces_le_iff hT hp (norm_nonneg H) q j U hU hD).mp le_rfl i
  rw [← norm_scaledSpatialJetTraceOfWeakWords_one (U i) (hU i (j-i.val))]
  refine (scaledSpatialJetTraceOfWeakWords_compare_one hf (U i) (hU i (j-i.val))).2.trans
    ((mul_le_mul_of_nonneg_left hH (pow_nonneg hp.le _)).trans_eq ?_)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hi]

set_option maxHeartbeats 17000000 in
theorem norm_scaledSlabSobolevOfPhysicalTraces_le_of_timeLayers
    {T freq B : ℝ} (hT : 0 ≤ T) (hf : 1 ≤ freq) (hB : 0 ≤ B) (q j : ℕ)
    (U : Fin (q+1) → List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ (i : Fin (q+1)) m t, HasSpatialWeakDerivativesTo m (fun w => U i w t))
    (hD : ∀ (i : Fin q) w (t : Icc (0:ℝ) T), w.length ≤ j-i.succ.val →
      HasDerivWithinAt (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t)
    (h : ∀ i : Fin (q+1), ‖spatialSobolevTraceSize (U i) (j-i.val)‖ ≤ B) :
    ‖scaledSlabSobolevOfPhysicalTraces hT (zero_lt_one.trans_le hf) q j U hU hD‖ ≤
      angularFourierFactor*B := by
  let hp := zero_lt_one.trans_le hf
  apply (norm_scaledSlabSobolevOfPhysicalTraces_le_iff hT hp (mul_nonneg angularFourierFactor_pos.le hB)
    q j U hU hD).mpr
  intro i
  refine (scaledSpatialJetTraceOfWeakWords_compare_one hf (U i) (hU i (j-i.val))).1.trans ?_
  rw [norm_scaledSpatialJetTraceOfWeakWords_one]
  refine (mul_le_mul_of_nonneg_left (h i) angularFourierFactor_pos.le).trans ?_
  apply le_mul_of_one_le_left (mul_nonneg angularFourierFactor_pos.le hB)
  simpa only [pow_zero] using pow_le_pow_right₀ hf (Nat.zero_le i.val)

end ChaplyginBlowup.Acoustic
