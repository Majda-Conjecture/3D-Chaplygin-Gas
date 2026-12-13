import ChaplyginBlowup.CoupledPhysicalEnergy

/-! The solenoidal velocity has the continuous trace obtained by
subtracting the acoustic gradient from the total velocity. This gives
its zero-order bound on the same weighted trajectory. -/

noncomputable section

open Set Filter MeasureTheory

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5800000 in
theorem AcousticDriveSolution.exists_coupledVelocity_traceBound {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J u : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    (W : Trace T EnergySpace)
    (hW : (jointEnergyTrace hT.le W : SpaceTime → AcousticFibre) =ᵐ[
      (timeMeasure T).prod (volume : Measure Space)] fun z =>
        energyPairMap (Y.state.p z,u z+Y.state.q z)) :
    ∃ U : Trace T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le U t x = u (t,x)) ∧
      ‖U‖ ≤ ‖acousticVectorL2‖*(‖W‖+‖Y.energyTrace‖) := by
  let P := acousticVectorL2
  let A : Trace T SpatialL2 := ⟨fun t => P (W t),P.continuous.comp W.continuous⟩
  let B : Trace T SpatialL2 :=
    ⟨fun t => P (Y.energyTrace t),P.continuous.comp Y.energyTrace.continuous⟩
  let U := A-B
  have hY := Y.state_eq_jointEnergyTrace
  refine ⟨U,?_,?_⟩
  · filter_upwards [jointEnergyTrace_ae hT.le W,jointEnergyTrace_ae hT.le Y.energyTrace,
      Measure.ae_ae_of_ae_prod hW,Measure.ae_ae_of_ae_prod hY]
      with t hW₁ hY₁ hW₂ hY₂
    let s := projIcc 0 T hT.le t
    filter_upwards [hW₁,hY₁,hW₂,hY₂,acousticVectorL2_ae (W s),acousticVectorL2_ae (Y.energyTrace s),
      Lp.coeFn_sub (A s) (B s)] with x hw hy hw' hy' ha hb hs
    change (A s-B s) x = (A s) x-(B s) x at hs
    have h₁ : W s x = energyPairMap (Y.state.p (t,x),u (t,x)+Y.state.q (t,x)) := hw.symm.trans hw'
    have h₂ : Y.energyTrace s x = Y.state.kineticPair (t,x) := hy.symm.trans hy'.symm
    change (A s-B s) x = u (t,x)
    rw [hs,show A s x = (W s x).snd from ha,show B s x = (Y.energyTrace s x).snd from hb,h₁,h₂]
    change u (t,x)+Y.state.q (t,x)-Y.state.q (t,x) = u (t,x)
    exact add_sub_cancel_right _ _
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖P (W t)-P (Y.energyTrace t)‖ ≤ _
    calc
      _ ≤ ‖P (W t)‖+‖P (Y.energyTrace t)‖ := norm_sub_le _ _
      _ ≤ ‖P‖*‖W‖+‖P‖*‖Y.energyTrace‖ := add_le_add
        ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (W.norm_coe_le_norm t) (norm_nonneg P)))
        ((P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (Y.energyTrace.norm_coe_le_norm t) (norm_nonneg P)))
      _ = _ := (mul_add _ _ _).symm

end ChaplyginBlowup.Acoustic
