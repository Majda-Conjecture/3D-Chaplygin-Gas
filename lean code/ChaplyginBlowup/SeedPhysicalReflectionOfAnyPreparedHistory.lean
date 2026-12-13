import ChaplyginBlowup.SeedActualReflectedFiniteFamily
import ChaplyginBlowup.SeedPreparedRayFromCoefficients
import ChaplyginBlowup.SeedPreparedParticleMapsForPhase

/-! The history can be the one already returned by the quantitative
estimates. Its fields, its phase, its finite sum and its residual are
retained throughout the reflection argument. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.finite_family_physical_reflection
    {X₀ τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (scale : 2 ≤ X₀) (hτ : 0 < τ) (hμ : 0 < μ) (hN : 2 ≤ N) :
    let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    (∀ j ∈ Finset.Icc 1 N, ∀ e ∈ S ×ˢ (univ : Set ℝ), V j (soundProfileInputReflect e) = soundStateReflect (V j e)) ∧
    ∀ freq : ℝ, let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
      let F (z : SpaceTime) := soundJetResidual (U z) (fderivWithin ℝ U S z)
      ∀ z ∈ S, U (soundSpaceReflect z) = soundStateReflect (U z) ∧ F (soundSpaceReflect z) = soundStateReflect (F z) := by
  intro S W
  obtain ⟨X,Y,sX,_,inv,ini,ode,phase,base⟩ := data.particle_maps_for_its_phase scale hτ hμ
  obtain ⟨cutoff,ray⟩ := data.first_ray_from_coefficients scale hτ hμ hN
  have even : Function.Even (fun x => a (0,x)) := by
    intro x
    change a (0,-x) = a (0,x)
    rw [cutoff,cutoff,smul_neg,SpatialCutoff.cutoff_even]
  obtain ⟨profiles,graph⟩ := data.profiles_reflect_on_selected_flow scale hτ hμ hN (sX.of_le (by simp))
    inv ini ode phase (fun z hz => (ray z hz).2) even base
  refine ⟨profiles,?_⟩
  intro freq U F z hz
  exact ⟨graph freq z hz,data.residual_reflect_of_graph hτ hμ freq (graph freq) z hz⟩

end ChaplyginBlowup.Seed
