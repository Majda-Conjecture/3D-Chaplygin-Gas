import ChaplyginBlowup.ScaledSpatialJetTraceTimeDerivative
import ChaplyginBlowup.ScaledSlabSobolevGraph

/-! The normalized time graph contains the actual physical traces once
their adjacent strong derivatives have been established. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 8500000 in
/-- Store the exact space and time derivatives in the manuscript's scaled
closed slab norm. Each level is read on the same physical field. -/
def scaledSlabSobolevOfPhysicalTraces {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q j : ℕ) (U : Fin (q+1) → List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ (i : Fin (q+1)) m t, HasSpatialWeakDerivativesTo m (fun w => U i w t))
    (hD : ∀ (i : Fin q) w (t : Icc (0:ℝ) T), w.length ≤ j-i.succ.val →
      HasDerivWithinAt (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t) :
    scaledSlabSobolevGraph K hT hf q j := by
  let V (i : Fin (q+1)) := (freq⁻¹^i.val) •
    scaledSpatialJetTraceOfWeakWords hf (U i) (hU i (j-i.val))
  refine ⟨V,mem_scaledSlabTimeJetGraph_of_hasDerivWithinAt hT freq _ V ?_⟩
  intro i t
  let A := scaledSpatialJetTraceOfWeakWords hf (U i.castSucc) (hU i.castSucc (j-i.succ.val))
  let B := scaledSpatialJetTraceOfWeakWords hf (U i.succ) (hU i.succ (j-i.succ.val))
  have hLower (s : ℝ) :
      slabSobolevSpatialStep K hf j q i (traceExtension hT (V i.castSucc) s) =
        freq⁻¹^i.val • traceExtension hT A s := by
    simp only [traceExtension,V,ContinuousMap.smul_apply,map_smul,slabSobolevSpatialStep,A,
      Fin.val_castSucc]
    rw [lowerScaledSpatialJetGraph_traceOfWeakWords hf _ (U i.castSucc)
      (hU i.castSucc (j-i.castSucc.val)) (hU i.castSucc (j-i.succ.val))]
  have hScale : freq • V i.succ t = (freq⁻¹^i.val) • B t := by
    change freq • ((freq⁻¹^(i.val+1)) • B t) = (freq⁻¹^i.val) • B t
    rw [smul_smul,pow_succ',← mul_assoc,mul_inv_cancel₀ hf.ne',one_mul]
  have hAB : HasDerivWithinAt (traceExtension hT A) (B t) (Icc 0 T) t :=
    scaledSpatialJetTraceOfWeakWords_hasDerivWithinAt hT hf (U i.castSucc) (U i.succ)
      _ _ t (fun w hw => hD i w t hw)
  rw [funext hLower,hScale]
  exact hAB.const_smul (freq⁻¹^i.val)

theorem scaledSlabSobolevValue_ofPhysicalTraces {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q j : ℕ) (U : Fin (q+1) → List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ (i : Fin (q+1)) m t, HasSpatialWeakDerivativesTo m (fun w => U i w t))
    (hD : ∀ (i : Fin q) w (t : Icc (0:ℝ) T), w.length ≤ j-i.succ.val →
      HasDerivWithinAt (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t)
    (t : Icc (0:ℝ) T) :
    scaledSlabSobolevValue (K := K) hT hf q j t (scaledSlabSobolevOfPhysicalTraces hT hf q j U hU hD) =
      U 0 [] t := by
  let z : SpatialJetIndex j := ⟨⟨0,Nat.zero_lt_succ j⟩,Fin.elim0⟩
  change spatialJetRead freq j z
    (((freq⁻¹^(0 : ℕ)) • scaledSpatialJetTraceOfWeakWords hf (U 0) (hU 0 j)) t).1 = _
  simp only [pow_zero,one_smul,spatialJetRead_scaledSpatialJetTraceOfWeakWords,z,List.ofFn_zero,List.map_nil]

end ChaplyginBlowup.Acoustic
