import ChaplyginBlowup.ScaledSlabSobolevFromPhysicalTraces

/-! Read the actual Sobolev estimates in the time graph of the manuscript,
with the precise power of the positive frequency at each time level. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 8000000 in
theorem norm_scaledSlabSobolevOfPhysicalTraces_le_iff {T freq C : ℝ}
    (hT : 0 ≤ T) (hf : 0 < freq) (hC : 0 ≤ C)
    (q j : ℕ) (U : Fin (q+1) → List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ (i : Fin (q+1)) m t, HasSpatialWeakDerivativesTo m (fun w => U i w t))
    (hD : ∀ (i : Fin q) w (t : Icc (0:ℝ) T), w.length ≤ j-i.succ.val →
      HasDerivWithinAt (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t) :
    ‖scaledSlabSobolevOfPhysicalTraces hT hf q j U hU hD‖ ≤ C ↔
      ∀ i : Fin (q+1),
        ‖scaledSpatialJetTraceOfWeakWords hf (U i) (hU i (j-i.val))‖ ≤ freq^i.val*C := by
  change ‖(fun i : Fin (q+1) => (freq⁻¹^i.val) •
    scaledSpatialJetTraceOfWeakWords hf (U i) (hU i (j-i.val)))‖ ≤ C ↔ _
  rw [pi_norm_le_iff_of_nonneg hC]
  apply forall_congr'
  intro i
  change ‖(freq⁻¹^i.val) • scaledSpatialJetTraceOfWeakWords hf (U i) (hU i (j-i.val))‖ ≤ C ↔ _
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hf.le) _),inv_pow]
  exact inv_mul_le_iff₀ (pow_pos hf i.val)

end ChaplyginBlowup.Acoustic
