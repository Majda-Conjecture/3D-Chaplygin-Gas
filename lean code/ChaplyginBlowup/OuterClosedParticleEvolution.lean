import ChaplyginBlowup.ClosedParticleFlowReflection

/-! Select the two-time particle maps from the velocity on the closed time
interval. The continuation uses the endpoint velocity outside the interval. -/
noncomputable section

open Set
open scoped NNReal Topology

namespace ChaplyginBlowup.Acoustic

/-- Bounded speed and a uniform spatial Lipschitz bound on the time slab give
a jointly continuous evolution by homeomorphisms, its physical one-sided
path equations, and its displacement and spatial distortion estimates. -/
theorem exists_closed_particle_evolution {T : ℝ} (hT : 0 ≤ T) (v : SpaceTime → Space)
    (V K : ℝ≥0) (hv : ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)))
    (hV : ∀ t ∈ Icc 0 T, ∀ x, ‖v (t,x)‖ ≤ V)
    (hK : ∀ t ∈ Icc 0 T, LipschitzWith K (fun x => v (t,x))) :
    ∃ Φ : ℝ → ℝ → Space ≃ₜ Space,
      Continuous (fun z : ℝ × ℝ × Space => Φ z.1 z.2.1 z.2.2) ∧
      (∀ t s x, (Φ t s).symm x = Φ s t x) ∧
      (∀ t x, Φ t t x = x) ∧ (∀ t r s x, Φ t r (Φ r s x) = Φ t s x) ∧
      (∀ t ∈ Icc 0 T, ∀ s x, HasDerivWithinAt (fun q => Φ q s x)
        (v (t,Φ t s x)) (Icc 0 T) t) ∧
      (∀ t s x, dist (Φ t s x) x ≤ V * |t-s|) ∧
      ∀ t s, LipschitzWith ⟨Real.exp (K*|t-s|),(Real.exp_pos _).le⟩ (Φ t s) := by
  let w (t : ℝ) (x : Space) := v (projIcc 0 T hT t,x)
  have hw : Continuous (Function.uncurry w) := hv.comp_continuous
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
    (fun z => ⟨(projIcc 0 T hT z.1).property,mem_univ _⟩)
  have lip (t : ℝ) : LipschitzWith K (w t) := hK _ (projIcc 0 T hT t).property
  have speed (t : ℝ) (x : Space) : ‖w t x‖ ≤ V := hV _ (projIcc 0 T hT t).property x
  obtain ⟨G,start,ode,comp,distortion,_⟩ := exists_particleFlow hw lip
  have joint := continuous_particleFlow_of_bounded_speed speed G start ode comp distortion
  have slices (t s : ℝ) : Continuous (G t s) :=
    joint.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  let Φ := particleFlowHomeomorph G start comp slices
  refine ⟨Φ,joint,fun _ _ _ => rfl,start,comp,?_,?_,?_⟩
  · intro t ht s x
    change HasDerivWithinAt (fun q => G q s x) (v (t,G t s x)) (Icc 0 T) t
    simpa only [w,projIcc_of_mem hT ht] using (ode t s x).hasDerivWithinAt (s := Icc 0 T)
  · intro t s x
    have move := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q _ => (ode q s x).hasDerivWithinAt (s := univ)) (fun q _ => speed q (G q s x))
      (mem_univ s) (mem_univ t)
    change dist (G t s x) x ≤ _
    simpa only [dist_eq_norm,Real.norm_eq_abs,start] using move
  · intro t s
    exact LipschitzWith.of_dist_le_mul (distortion t s)

end ChaplyginBlowup.Acoustic
