import ChaplyginBlowup.ExactPacketParticleRiccati
import ChaplyginBlowup.ClosedParticleFlowOnSlowClock

/-! The material Riccati equation in the manuscript's slow variables.
The label and the positive Mach number are fixed throughout the rate. -/

noncomputable section
open Set ContinuousLinearMap
namespace ChaplyginBlowup.Seed
open Acoustic

def slowParticleMap (μ : ℝ) (Φ : ℝ → Space ≃ₜ Space) (w : SpaceTime) : Space :=
  Φ (w.1/μ) w.2

/-- The spatial gradient of the Eulerian slow velocity at this particle. -/
def slowParticleVelocityGradient (μ : ℝ) (f : Flow) (Φ : ℝ → Space ≃ₜ Space)
    (w : SpaceTime) : Space →L[ℝ] Space :=
  velocityJacobian (fun z => μ⁻¹ • f.v (z.1/μ) z.2) (flowLift (slowParticleMap μ Φ) w)

theorem slowParticleVelocityGradient_eq_scaled (μ : ℝ) (f : Flow) (Φ : ℝ → Space ≃ₜ Space)
    (τ : ℝ) (a : Space) :
    slowParticleVelocityGradient μ f Φ (τ,a) =
      μ⁻¹ • velocityJacobian (Function.uncurry f.v) (τ/μ,Φ (τ/μ) a) := by
  change fderiv ℝ (μ⁻¹ • f.v (τ/μ)) (Φ (τ/μ) a) = μ⁻¹ • fderiv ℝ (f.v (τ/μ)) (Φ (τ/μ) a)
  rw [fderiv_const_smul_field,Pi.smul_apply]

theorem ExactPhysicalPacketCurvature.slow_particle_riccati
    {μ T U L absolute budget : ℝ} {f : Flow} (physical : ExactPhysicalPacketCurvature T absolute budget f)
    {Φ : ℝ → Space ≃ₜ Space}
    (regular : ClosedSlabFlowRegularity U (fun w => Φ w.1 w.2) (Function.uncurry f.v))
    (hμ : 0 < μ) (window : U ≤ T) (slow : L/μ ≤ U) (a : Space) (τ : Icc (0:ℝ) L) :
    let M (s : ℝ) := slowParticleVelocityGradient μ f Φ (s,a)
    let H := slowPressureSpatialHessian μ f ((τ:ℝ),Φ (τ/μ) a)
    HasDerivWithinAt M (-(H+(M τ).comp (M τ))) (Icc 0 L) (τ:ℝ) := by
  intro M H
  let A (s : ℝ) := velocityJacobian (Function.uncurry f.v) (s,Φ s a)
  let J := fderiv ℝ (gradient (fun y : Space => (1-((f.ρ (τ/μ) y)⁻¹)^2)/2)) (Φ (τ/μ) a)
  have scale (s : ℝ) : M s = μ⁻¹ • A (s/μ) := slowParticleVelocityGradient_eq_scaled μ f Φ s a
  have pressure : H = (μ^2)⁻¹ • J := slowPressureSpatialHessian_eq_scaled μ f τ (Φ (τ/μ) a)
  have map : MapsTo (fun s : ℝ => s/μ) (Icc 0 L) (Icc 0 U) :=
    fun s hs => ⟨div_nonneg hs.1 hμ.le,(div_le_div_of_nonneg_right hs.2 hμ.le).trans slow⟩
  have dτ : HasDerivWithinAt (fun s : ℝ => s/μ) μ⁻¹ (Icc 0 L) (τ:ℝ) := by
    simpa only [id_eq,one_div] using ((hasDerivAt_id (τ:ℝ)).div_const μ).hasDerivWithinAt (s := Icc 0 L)
  have phys : HasDerivWithinAt A (-(J+(A (τ/μ)).comp (A (τ/μ)))) (Icc 0 U) (τ/μ) :=
    physical.particle_velocity_gradient_rate regular window a ⟨τ/μ,map τ.property⟩
  have d := ((phys.scomp (τ:ℝ) dτ map).const_smul μ⁻¹)
  have identity : μ⁻¹ • (μ⁻¹ • (-(J+(A (τ/μ)).comp (A (τ/μ))))) = -(H+(M τ).comp (M τ)) := by
    rw [pressure,scale,smul_comp,comp_smul]
    simp only [smul_neg,smul_add,smul_smul,pow_two,mul_inv_rev]
  rw [identity] at d
  exact d.congr_of_mem (fun s _ => scale s) τ.property

end ChaplyginBlowup.Seed
