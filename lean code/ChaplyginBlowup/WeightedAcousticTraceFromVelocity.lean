import ChaplyginBlowup.WeightedCoupledVelocityTrace
import ChaplyginBlowup.JacobiEulerianLinearTrace

/-! The acoustic trace of the weighted inverse is the total trace
with the Jacobi velocity removed. Its base bound can therefore use
the total inverse and the ordinary Jacobi velocity bound. -/

noncomputable section

open Set Filter MeasureTheory

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6750000 in
theorem AcousticDriveSolution.energyTrace_eq_sub_coupledVelocity {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J u : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J) (W : Trace T EnergySpace) (U : Trace T SpatialL2)
    (hW : (jointEnergyTrace hT.le W : SpaceTime → AcousticFibre) =ᵐ[
      (timeMeasure T).prod (volume : Measure Space)] fun z =>
        energyPairMap (Y.state.p z,u z+Y.state.q z))
    (hU : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le U t x = u (t,x)) :
    let P := acousticVectorInsert.compLeftContinuous ℝ (Icc (0:ℝ) T)
    Y.energyTrace = W-P U ∧ ‖Y.energyTrace‖ ≤ ‖W‖+‖U‖ := by
  intro P
  have hW' : W = Y.energyTrace+P U := by
    apply traceToLp_injective_of_pos hT
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le W,traceToLp_ae hT.le (Y.energyTrace+P U),
      jointEnergyTrace_ae hT.le W,jointEnergyTrace_ae hT.le Y.energyTrace,
      Measure.ae_ae_of_ae_prod hW,Measure.ae_ae_of_ae_prod Y.state_eq_jointEnergyTrace,hU]
      with t hWt hAt hWj hYj hWs hYs hUt
    rw [hWt,hAt]
    let s := projIcc 0 T hT.le t
    have hI : ∀ᵐ x ∂(volume : Measure Space), P U s x = energyPairMap (0,U s x) :=
      acousticVectorInsert_ae (U s)
    change W s = Y.energyTrace s+P U s
    apply Lp.ext
    filter_upwards [hWj,hYj,hWs,hYs,hUt,hI,Lp.coeFn_add (Y.energyTrace s) (P U s)]
      with x hw hy hs hy' hu hi he
    change (Y.energyTrace s+P U s) x = Y.energyTrace s x+P U s x at he
    change jointEnergyTrace hT.le W (t,x) = W s x at hw
    change jointEnergyTrace hT.le Y.energyTrace (t,x) = Y.energyTrace s x at hy
    change U s x = u (t,x) at hu
    rw [← hw,hs,he,← hy,← hy',hi,hu]
    change energyPairMap (Y.state.p (t,x),u (t,x)+Y.state.q (t,x)) =
      energyPairMap (Y.state.p (t,x),Y.state.q (t,x))+energyPairMap (0,u (t,x))
    rw [← map_add]
    change energyPairMap (Y.state.p (t,x),u (t,x)+Y.state.q (t,x)) =
      energyPairMap (Y.state.p (t,x)+0,Y.state.q (t,x)+u (t,x))
    rw [add_zero,add_comm (Y.state.q (t,x)) (u (t,x))]
  have he : Y.energyTrace = W-P U := by rw [hW',add_sub_cancel_right]
  refine ⟨he,?_⟩
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl
    (((P.le_of_opNorm_le (acousticVectorTrace_norm_le T)) U).trans_eq (one_mul _)))

end ChaplyginBlowup.Acoustic
