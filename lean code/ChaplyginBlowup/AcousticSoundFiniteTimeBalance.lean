import ChaplyginBlowup.AcousticWeakBalanceC1Test
import ChaplyginBlowup.AcousticDriveSolution

/-! The actual acoustic density ratio uses only the first time and
space derivatives of sound speed in the weak product rule. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 5600000 in
theorem AcousticDriveSolution.soundRatio_weakBalance_contDiffOne
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ}
    {v J : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f J)
    (hc : ContDiffOn ℝ 1 c (Ioo 0 T ×ˢ (univ : Set Space))) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let V (z : SpaceTime) := vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z)
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let b (z : SpaceTime) := Y.source.p z+2*γ z*Y.state.p z
    MemLp (fun z => (c z)⁻¹) ∞ μ → MemLp v ∞ μ → MemLp γ ∞ μ →
    WeakBalanceOn (Ioo 0 T) (fun z => c z*Y.state.p z) (fun z => c z • V z)
      (fun z => c z*b z+timePartial c z*Y.state.p z-⟪spatialGradient c z,V z⟫) := by
  intro μ V γ b hcInv hv hγ
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  have hP : MemLp Y.state.p 2 μ := P.lipschitz.comp_memLp P.map_zero Y.state_l2
  have hQ : MemLp Y.state.q 2 μ := Q.lipschitz.comp_memLp Q.map_zero Y.state_l2
  have hForce : MemLp Y.source.p 2 μ := P.lipschitz.comp_memLp P.map_zero Y.source_l2
  have hV : MemLp V 2 μ := (hQ.smul hcInv).sub (hv.smul hP)
  have hb : MemLp b 2 μ := hForce.add (hP.mul' (hγ.const_mul 2))
  exact Y.mass_equation.mul_coefficient_contDiffOne isOpen_Ioo
    (locallyIntegrableOn_openSlab_of_memLp hP) (locallyIntegrableOn_openSlab_of_memLp hV)
    (locallyIntegrableOn_openSlab_of_memLp hb)
    (hc.mono (fun z hz => ⟨hz,mem_univ z.2⟩))

end ChaplyginBlowup.Acoustic
