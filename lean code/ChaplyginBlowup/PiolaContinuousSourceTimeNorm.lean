import ChaplyginBlowup.JacobiPiolaDisplacementJets
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! Use the real continuous value source also as an integrable source
in the second right hand side, preserving its spatial weak derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
theorem timeSobolev_bound_of_continuousPhysicalSource {T : ℝ} (hT : 0 ≤ T) (m : ℕ)
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    let P (l : List Space) := slabSpatialSlices T (traceToLp hT (U l))
    HasSpatialWeakDerivativesTo m P ∧
    (∀ᵐ t ∂timeMeasure T, (slabSpatialSlices T).symm (P []) t = traceExtension hT (U []) t) ∧
    labelTimeSobolevNorm P m ≤ (2:ℝ)^m*(Real.sqrt T*‖spatialSobolevTraceSize U m‖) := by
  intro P
  have hP : HasSpatialWeakDerivativesTo m P := by
    intro l e hl
    exact isSpatialWeakDerivative_slabSpatialSlices
      (hasTimeL2SpatialWeakDerivativesTo_of_traceJets hT m U hU l e hl)
  have hRep : ∀ᵐ t ∂timeMeasure T,
      (slabSpatialSlices T).symm (P []) t = traceExtension hT (U []) t := by
    have hTrace := traceToLp_ae hT (U [])
    filter_upwards [hTrace] with t ht
    simpa only [P,LinearIsometryEquiv.symm_apply_apply] using ht
  have hOp : ‖(traceToLp hT : Trace T SpatialL2 →L[ℝ] TimeL2 T SpatialL2)‖ ≤ Real.sqrt T := by
    unfold traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  refine ⟨hP,hRep,labelTimeSobolevNorm_le_of_wordMaximum P m (by positivity) ?_⟩
  intro k hk
  apply Finset.sup'_le
  intro i _
  let l := (List.ofFn i).map axis
  change ‖slabSpatialSlices T (traceToLp hT (U l))‖ ≤ Real.sqrt T*‖spatialSobolevTraceSize U m‖
  rw [LinearIsometryEquiv.norm_map]
  exact ((traceToLp hT).le_of_opNorm_le hOp (U l)).trans
    (mul_le_mul_of_nonneg_left (norm_coordinate_traceWord_le_sobolevTraceSize U hk i) (Real.sqrt_nonneg _))

end ChaplyginBlowup.Acoustic
