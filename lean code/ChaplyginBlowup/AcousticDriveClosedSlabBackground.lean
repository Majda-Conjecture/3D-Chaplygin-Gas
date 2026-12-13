import ChaplyginBlowup.AcousticDriveSolution
import ChaplyginBlowup.AcousticTimeExtension
import ChaplyginBlowup.PhysicalMassProjection

/-! Replacing the background outside the time interval preserves the
given acoustic state, pressure source, and continuous trace. This lets
one use bounded spatial representatives of the coefficients in the
Bessel source formula on a finite interval. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz

set_option maxHeartbeats 2500000 in
def AcousticDriveSolution.congr_background_on_openSlab {T : ℝ} {hT : 0 < T}
    {c c' f : SpaceTime → ℝ} {v v' J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    (hc : ∀ t ∈ Ioo 0 T, ∀ x, c (t,x) = c' (t,x))
    (hv : ∀ t ∈ Ioo 0 T, ∀ x, v (t,x) = v' (t,x)) :
    AcousticDriveSolution T hT c' v' f J := by
  let O : Set SpaceTime := Prod.fst ⁻¹' Ioo 0 T
  have hOpen : IsOpen O := isOpen_Ioo.preimage continuous_fst
  have hC : EqOn c c' O := fun ⦃z⦄ hz => hc z.1 hz z.2
  have hV : EqOn v v' O := fun ⦃z⦄ hz => hv z.1 hz z.2
  have hVel (t : ℝ) (ht : t ∈ Ioo 0 T) : (fun x => v (t,x)) = (fun x => v' (t,x)) :=
    funext (hv t ht)
  have hSkew (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      velocitySkew v (t,x) = velocitySkew v' (t,x) := by
    simp only [velocitySkew,velocityJacobian,hVel t ht]
  have hMat : EqOn (materialDerivative v c) (materialDerivative v' c') O := by
    intro z hz
    have he : c =ᶠ[𝓝 z] c' := Filter.mem_of_superset (hOpen.mem_nhds hz) hC
    simp only [materialDerivative,he.fderiv_eq (𝕜 := ℝ),hV hz]
  refine ⟨Y.state,Y.source,Y.energyTrace,Y.state_sobolev,Y.source_sobolev,Y.state_l2,Y.source_l2,
    Y.zero_trace,Y.trace_rep,?_,?_,?_,?_⟩
  · filter_upwards [ae_timeInterior T,Y.vector_source] with t ht h
    obtain ⟨H,g,hSolve,hRaw,hGrad,hPot⟩ := h
    refine ⟨H,g,?_,?_,hGrad,hPot⟩
    · simpa only [← hc t ht] using hSolve
    · exact hRaw.mono fun x hx => by simpa only [← hSkew t ht x] using hx
  · apply Y.scalar_source.trans
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)] with z hz
    rw [hC hz]
  · apply Y.mass_equation.congr_time (fun _ _ => rfl)
    · intro z hz
      simp only [hC hz,hV hz]
    · intro z hz
      simp only [spatialDivergence_congr hOpen hV hz,hMat hz,hC hz]
  · apply Y.potential_equation.congr_time (fun _ _ => rfl) (fun _ _ => rfl)
    intro z hz
    simp only [hC hz,hV hz]

end ChaplyginBlowup.Acoustic
