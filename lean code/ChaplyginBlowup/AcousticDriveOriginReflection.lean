import ChaplyginBlowup.AcousticDriveSolution
import ChaplyginBlowup.AcousticMassSourceOriginReflection
import ChaplyginBlowup.WeakBalanceOriginReflection

/-! Reflection carries the actual original acoustic solution to the
reflected forcing, with the same zero initial trace. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 21000000 in
def AcousticDriveSolution.originReflection {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    (hc : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (hv : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x))
    (hcD : ∀ z ∈ slabInterior T, DifferentiableAt ℝ c z)
    (hvD : ∀ z ∈ slabInterior T, DifferentiableAt ℝ v z) :
    AcousticDriveSolution T hT c v (f ∘ soundSpaceReflect) (fun z => -J (soundSpaceReflect z)) := by
  let σ := (timeMeasure T).prod (volume : Measure Space)
  let Ω := velocitySkew v
  let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
  let r := soundSpaceReflect
  have hIn : ∀ᵐ z : SpaceTime ∂σ, z ∈ slabInterior T :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)).mono fun z hz => ⟨hz,mem_univ z.2⟩
  have hR : MapsTo r (slabInterior T) (slabInterior T) := fun z hz => ⟨hz.1,mem_univ _⟩
  have hC (z : SpaceTime) (hz : z ∈ slabInterior T) : c (r z) = c z := hc z.1 hz.1 z.2
  have hV (z : SpaceTime) (hz : z ∈ slabInterior T) : v (r z) = -v z := hv z.1 hz.1 z.2
  have hCoeff (z : SpaceTime) (hz : z ∈ slabInterior T) :=
    soundBackgroundReflection_materialCoefficients (slabInterior T).isOpen hR hvD hcD hV hC hz
  have hΩ (z : SpaceTime) (hz : z ∈ slabInterior T) : Ω (r z) = Ω z := by
    dsimp only [Ω,velocitySkew]
    rw [(hCoeff z hz).1]
  refine
    { state := Y.state.originReflection
      source := Y.source.originReflection
      energyTrace := soundTraceReflection T Y.energyTrace
      state_sobolev := Y.state_sobolev.originReflection
      source_sobolev := Y.source_sobolev.originReflection
      state_l2 := Variables.kineticPair_memLp_originReflection Y.state_l2
      source_l2 := Variables.kineticPair_memLp_originReflection Y.source_l2
      zero_trace := ?_
      trace_rep := Variables.kineticPair_trace_originReflection Y.state Y.energyTrace Y.trace_rep
      vector_source := ?_
      scalar_source := ?_
      mass_equation := ?_
      potential_equation := ?_ }
  · change soundSpatialReflection (Y.energyTrace (leftEndpoint hT.le)) = 0
    rw [Y.zero_trace,map_zero]
  · have hMass : ∀ᵐ t ∂timeMeasure T, ∀ x : Space, (c (t,-x))⁻¹ = (c (t,x))⁻¹ :=
      (ae_timeInterior T).mono fun t ht x => congrArg Inv.inv (hc t ht x)
    refine (Y.vector_source.originReflection hMass).congr_raw ?_
    filter_upwards [hIn] with z hz
    change -(J (r z)-Ω (r z) (Y.state.q (r z))) =
      -J (r z)-Ω z (-Y.state.q (r z))
    rw [hΩ z hz,map_neg]
    abel
  · have hs := (soundSlabReflection_measurePreserving T).quasiMeasurePreserving.ae_eq_comp Y.scalar_source
    filter_upwards [hs,hIn] with z hSrc hz
    change Y.source.p (r z) = (c (r z)^2)⁻¹*f (r z) at hSrc
    change Y.source.p (r z) = (c z^2)⁻¹*f (r z)
    rw [hSrc,hC z hz]
  · refine Y.mass_equation.originReflection.congr_slab EventuallyEq.rfl ?_ ?_
    · filter_upwards [hIn] with z hz
      change -vectorFlux (c (r z)) (v (r z)) (Y.state.q (r z)) (Y.state.p (r z)) =
        vectorFlux (c z) (v z) (-Y.state.q (r z)) (Y.state.p (r z))
      rw [hC z hz,hV z hz,vectorFlux,vectorFlux,smul_neg,smul_neg]
      abel
    · filter_upwards [hIn] with z hz
      change Y.source.p (r z)+2*γ (r z)*Y.state.p (r z) =
        Y.source.p (r z)+2*γ z*Y.state.p (r z)
      have hγ : γ (r z) = γ z := (hCoeff z hz).2.2
      rw [hγ]
  · refine Y.potential_equation.originReflection.congr_slab EventuallyEq.rfl
      (Eventually.of_forall fun _ => neg_zero) ?_
    filter_upwards [hIn] with z hz
    change scalarFlux (c (r z)) (v (r z)) (Y.state.q (r z)) (Y.state.p (r z))+Y.source.potential (r z) =
      scalarFlux (c z) (v z) (-Y.state.q (r z)) (Y.state.p (r z))+Y.source.potential (r z)
    rw [hC z hz,hV z hz,scalarFlux,scalarFlux,inner_neg_left,inner_neg_right]

end ChaplyginBlowup.Acoustic
