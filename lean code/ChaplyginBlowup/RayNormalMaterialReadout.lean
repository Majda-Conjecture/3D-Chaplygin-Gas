import ChaplyginBlowup.ParticleMaterialReadout
import ChaplyginBlowup.RayClosedNormalPaths

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Ray

open Acoustic TimeSobolev

theorem normal_materialDerivative_of_particle {T : ℝ} (hT : 0 < T)
    {X v m : SpaceTime → Space} (N : Space → Trace T Space)
    (M : Space → Trace T (Space →L[ℝ] Space)) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ 1 m S →
    (∀ t ∈ I, Function.Surjective (fun a => X (t,a))) →
    (∀ t ∈ I, ∀ a, HasDerivWithinAt (fun s => X (s,a)) (v (t,X (t,a))) I t) →
    (∀ a (t : I), N a t = m (t,X (t,a))) →
    (∀ a (t : I), M a t = fderiv ℝ (fun x => v (t,x)) (X (t,a))) →
    (∀ a (t : I), HasDerivWithinAt (traceExtension hT.le (N a))
      (-((M a t).adjoint (N a t))) I t) →
    ∀ z ∈ S, fderivWithin ℝ m S z (1,v z) =
      -((fderiv ℝ (fun x => v (z.1,x)) z.2).adjoint (m z)) := by
  intro I S hm hOnto hX hN hM hD
  refine fderivWithin_material_of_particle_readout hT hm hOnto hX ?_
  intro t ht a
  let s : I := ⟨t,ht⟩
  have h := hD a s
  rw [hM a s,hN a s] at h
  apply h.congr_of_mem _ ht
  intro r hr
  change m (r,X (r,a)) = N a (projIcc 0 T hT.le r)
  rw [show projIcc 0 T hT.le r = (⟨r,hr⟩ : I) from projIcc_of_mem hT.le hr]
  exact (hN a ⟨r,hr⟩).symm

end ChaplyginBlowup.Ray
