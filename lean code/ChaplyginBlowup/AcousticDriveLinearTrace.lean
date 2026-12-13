import ChaplyginBlowup.AcousticDriveSolution

/-! Uniqueness for the homogeneous physical acoustic equations makes
the continuous energy trace linear in the actual L² forcing. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

def AcousticDriveSolution.congr_rhs {T : ℝ} {hT : 0 < T}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {f f' : SpaceTime → ℝ} {J J' : SpaceTime → Space}
    (Z : AcousticDriveSolution T hT c v f J)
    (hf : f =ᵐ[(timeMeasure T).prod volume] f')
    (hJ : J =ᵐ[(timeMeasure T).prod volume] J') :
    AcousticDriveSolution T hT c v f' J' := by
  refine ⟨Z.state,Z.source,Z.energyTrace,Z.state_sobolev,Z.source_sobolev,Z.state_l2,Z.source_l2,
    Z.zero_trace,Z.trace_rep,?_,?_,Z.mass_equation,Z.potential_equation⟩
  · apply Z.vector_source.congr_raw
    exact hJ.mono fun z hz => congrArg (fun w => w-velocitySkew v z (Z.state.q z)) hz
  · exact Z.scalar_source.trans (hf.mono fun z hz => congrArg (fun s => (c z^2)⁻¹*s) hz)

set_option maxHeartbeats 9400000 in
theorem exists_acousticDrive_linearTrace {T : ℝ} (hT : 0 < T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hρ₀ : ∀ t, 0 < (c (t,0))⁻¹)
    (hρ : ∀ t, AEMeasurable (fun x => (c (t,x))⁻¹) volume)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    {C : ℝ} (hC : 0 ≤ C) :
    let F := JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space)
    let s (f : F) (z : SpaceTime) := (f z).fst
    let V (f : F) (z : SpaceTime) := (f z).snd
    (∀ f : F, Nonempty (AcousticDriveSolution T hT c v (s f) (V f))) →
    (∀ Z : AcousticDriveSolution T hT c v 0 0, Z.energyTrace = 0) →
    (∀ (f : F) (Z : AcousticDriveSolution T hT c v (s f) (V f)), ‖Z.energyTrace‖ ≤ C*‖f‖) →
    ∃ L : F →L[ℝ] Trace T EnergySpace, ‖L‖ ≤ C ∧
      (∀ f, ∃ Z : AcousticDriveSolution T hT c v (s f) (V f), Z.energyTrace = L f) ∧
      ∀ (f : F) (Z : AcousticDriveSolution T hT c v (s f) (V f)), Z.energyTrace = L f := by
  intro F s V hSolve hZero hEstimate
  let Z (f : F) := Classical.choice (hSolve f)
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  have hSub (f g : F) : (Z (f-g)).energyTrace = (Z f).energyTrace-(Z g).energyTrace := by
    let D := (Z f).sub hρ₀ hρ hSmall (Z g)
    let W := (Z (f-g)).sub hρ₀ hρ hSmall D
    have hs : s (f-g)-(s f-s g) =ᵐ[(timeMeasure T).prod volume] (0 : SpaceTime → ℝ) := by
      filter_upwards [Lp.coeFn_sub f g] with z hz
      change P ((f-g) z)-(P (f z)-P (g z)) = 0
      rw [show (f-g) z = f z-g z from hz,map_sub,sub_self]
    have hV : V (f-g)-(V f-V g) =ᵐ[(timeMeasure T).prod volume] (0 : SpaceTime → Space) := by
      filter_upwards [Lp.coeFn_sub f g] with z hz
      change Q ((f-g) z)-(Q (f z)-Q (g z)) = 0
      rw [show (f-g) z = f z-g z from hz,map_sub,sub_self]
    exact sub_eq_zero.mp (hZero (W.congr_rhs hs hV))
  let A := AddMonoidHom.ofMapSub (fun f => (Z f).energyTrace) hSub
  have hA (f : F) : ‖A f‖ ≤ C*‖f‖ := hEstimate f (Z f)
  let L := A.toRealLinearMap (AddMonoidHomClass.continuous_of_bound A C hA)
  refine ⟨L,opNorm_le_bound _ hC hA,fun f => ⟨Z f,rfl⟩,?_⟩
  intro f W
  let D := W.sub hρ₀ hρ hSmall (Z f)
  have hs : s f-s f =ᵐ[(timeMeasure T).prod volume] (0 : SpaceTime → ℝ) := by
    rw [sub_self]
  have hV : V f-V f =ᵐ[(timeMeasure T).prod volume] (0 : SpaceTime → Space) := by
    rw [sub_self]
  exact sub_eq_zero.mp (hZero (D.congr_rhs hs hV))

end ChaplyginBlowup.Acoustic
