import ChaplyginBlowup.OuterSeedFlowSpatialClass
import ChaplyginBlowup.FirstPacketActualParentFlow
import ChaplyginBlowup.SeedParticleFlowDisplacement

/-! Actual spatial flow inputs of the first completed profile. The
closed inverse representative retains the original particle maps. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

theorem FirstOuterRayPhysicalFlow.closed_map_displacement_and_determinant
    {μ S ℓ K B : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (Φ : ℝ → Space ≃ₜ Space) (same : EqOn Φ ray.maps (Icc 0 (S/μ)))
    (hB : 0 ≤ B) (speed : ∀ (t : Icc (0:ℝ) (S/μ)) x, ‖v (t,x)‖ ≤ B) :
    let T := S/μ
    ∀ (t : Icc (0:ℝ) T) x,
      ‖Φ t x-x‖ ≤ B*T ∧ ‖(Φ t).symm x-x‖ ≤ B*T ∧
      |(fderiv ℝ (Φ t : Space → Space) x).det| ≤ 6*K^3 ∧
      |(fderiv ℝ ((Φ t).symm : Space → Space) x).det| ≤ 6*K^3 := by
  intro T
  have move (t : Icc (0:ℝ) T) (x : Space) : ‖ray.maps t x-x‖ ≤ B*T := by
    have h := particleFlow_displacement_le (X := fun w : SpaceTime => ray.maps w.1 w.2)
      (fun s hs y => ray.regular.path_rate ⟨s,hs⟩ y)
      (fun s hs y => speed ⟨s,hs⟩ y) (left_mem_Icc.mpr ray.time_pos.le) t.property x
    rw [ray.initial, sub_zero, abs_of_nonneg t.property.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left t.property.2 hB)
  have slice {F : SpaceTime → Space}
      (hs : ContDiffOn ℝ ∞ F (Icc (0:ℝ) T ×ˢ (univ : Set Space))) (t : Icc (0:ℝ) T) :
      Differentiable ℝ (fun x => F (t,x)) :=
    (contDiffOn_univ.mp (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))).differentiable (by simp)
  intro t x
  rw [same t.property]
  have backward : ‖fderiv ℝ ((ray.maps t).symm : Space → Space) x‖ ≤ K := by
    have eq := inverseFlowJacobian_eq_fderiv_symm ray.maps t ((ray.maps t).symm x)
      (slice ray.smooth_forward t) (slice ray.smooth_inverse t)
    simpa only [eq, Homeomorph.apply_symm_apply] using (ray.distortion t ((ray.maps t).symm x)).2
  refine ⟨move t x, ?_,
    (abs_det_spaceMap_le _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (ray.distortion t x).1 3) (by norm_num)),
    (abs_det_spaceMap_le _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) backward 3) (by norm_num))⟩
  simpa only [Homeomorph.apply_symm_apply, norm_sub_rev] using move t ((ray.maps t).symm x)

/-- The actual weighted parent supplies the spatial derivative class.
The original subsonic range supplies displacement caps, and the original
distortion supplies both determinant caps. No map bounds are postulated. -/
theorem exists_first_ray_closed_inverse_spatial_class :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ S ℓ K R B : ℝ} {u : Flow}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
      (coeff : ClosedSoundVelocityRepresentatives ray.time_pos (3/4)
        (fun w : SpaceTime => (u.ρ w.1 w.2)⁻¹) (Function.uncurry u.v))
      (Φ : ℝ → Space ≃ₜ Space),
      EqOn Φ ray.maps (Icc 0 (S/μ)) → 1 ≤ K → 1 ≤ R →
      WeightedSeedStateClass u (S/μ) (5/4) R B →
      (∀ (t : Icc (0:ℝ) (S/μ)) x,
        coeff.C (t,x) ≤ 5/4 ∧ ‖coeff.V (t,x)‖ ≤ (1/2)*coeff.C (t,x)) →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let X (w : SpaceTime) := Φ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧
        Real.log H+Real.log r+A ≤ C*(1+Real.log (1+T)+Real.log K+B) ∧
        (∀ (t : I) x,
          ‖X (t,x)-x‖ ≤ T ∧ ‖Y (t,x)-x‖ ≤ T ∧
          |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ 6*K^3 ∧
          |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ 6*K^3) ∧
        ∀ (t : I) j, 0 < j → ∀ x,
          ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ H*weight j A r ∧
          ‖iteratedFDeriv ℝ j (fun y => Y (t,y)) x‖ ≤ H*weight j A r := by
  obtain ⟨C,hC,spatial⟩ := exists_first_ray_particle_spatial_class
  refine ⟨C,hC,?_⟩
  intro μ S ℓ K R B u ray coeff Φ same hK hR state range T I X Y
  obtain ⟨H,r,A,hH,hr,hA,cost,_two,maps⟩ := spatial ray hK (by norm_num) (by norm_num) hR state
    ((coeff.velocity_closed.congr coeff.velocity_agree.symm).prodMk
      (coeff.sound_closed.congr coeff.sound_eq.symm))
  have speed (t : I) (x : Space) : ‖u.v t x‖ ≤ 1 := by
    have h := range t x
    rw [coeff.velocity_agree (show ((t:ℝ),x) ∈ I ×ˢ (univ : Set Space) from
      ⟨t.property,mem_univ _⟩)] at h
    change coeff.C (t,x) ≤ 5/4 ∧ ‖u.v t x‖ ≤ (1/2)*coeff.C (t,x) at h
    linarith only [h.1,h.2]
  refine ⟨H,r,A,hH,hr,hA,cost,?_,?_⟩
  case refine_1 =>
    simpa only [one_mul] using ray.closed_map_displacement_and_determinant Φ same zero_le_one speed
  intro t j hj x
  simpa only [X,Y,same t.property] using maps j hj t x

end ChaplyginBlowup.Seed
