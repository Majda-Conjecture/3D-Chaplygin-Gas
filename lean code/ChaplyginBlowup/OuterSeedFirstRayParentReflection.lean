import ChaplyginBlowup.OuterSeedFirstPacketTimeGrades
import ChaplyginBlowup.OuterSeedFirstPacketVelocityWords
import ChaplyginBlowup.ClosedParticleFlowReflection
import ChaplyginBlowup.ClosedParentSoundTensorTime
import ChaplyginBlowup.SeedClosedParentMeasuredWords
import ChaplyginBlowup.SeedAmplitudeReflection

/-! The retained exact parent symmetry passes to the actual positive-time
ray, its phase normal, and the leading amplitude on its own closed window. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Seed

open Acoustic Ray DerivativeWeight

set_option maxHeartbeats 11000000 in
/-- The fixed-seed parity determines the parity of the original positive
and inverse maps and of the phase and normal used in the packet. -/
theorem FirstOuterRayPhysicalFlow.closed_reflection_of_exact_seed
    {μ S ℓ K Tseed freq R G B : ℝ} {b : ℕ} {u : Flow}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => u.v z.1 z.2))
    (hT : S/μ ≤ Tseed) (hR : 0 < R)
    (state : FirstOuterSeedState true (S/μ) Tseed freq R G b u B) (m₀ : Space) :
    let I := Icc (0:ℝ) (S/μ)
    let slab := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
    let X (z : SpaceTime) := ray.maps z.1 z.2
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let m (z : SpaceTime) := (velocityJacobian Y z).adjoint m₀
    let φ (z : SpaceTime) := innerSL ℝ m₀ (Y z)
    (∀ z ∈ slab, W (soundSpaceReflect z) = soundStateReflect (W z)) ∧
    (∀ z ∈ slab, m (soundSpaceReflect z) = m z) ∧
    (∀ (t : I) x, X (t,-x) = -X (t,x) ∧ Y (t,-x) = -Y (t,x)) ∧
    (∀ z ∈ slab, φ (soundSpaceReflect z) = -φ z) := by
  intro I slab W X Y m φ
  let v (z : SpaceTime) := u.v z.1 z.2
  have hW : ContDiffOn ℝ ∞ W slab :=
    state.parent.smooth.mono (prod_mono (Icc_subset_Icc_right hT) Subset.rfl)
  have hParity (t : I) (x : Space) := state.parent.parity
    ⟨t, t.property.1, t.property.2.trans hT⟩ x
  obtain ⟨_,_,chooseWords⟩ := exists_exactParent_cylinderWords_to_order 0
  obtain ⟨H,r,A,hH,hr,_,_,hWords⟩ :=
    chooseWords ray.time_pos hT (by norm_num : 0 ≤ (5:ℝ)/4) hR le_rfl state.parent.solves state.weighted hW
  have hv := (hWords.full_state_total_jets ray.time_pos hr (zero_le_one.trans hH) hW).2.2
  let J : ℝ≥0 := ⟨(H+1)*weight 1 A (4*r), by unfold weight; positivity⟩
  have hV (t : I) : Differentiable ℝ (fun x => v (t,x)) :=
    (contDiffOn_univ.mp (ray.smooth_velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))).differentiable (by simp)
  have hLip (t : ℝ) (ht : t ∈ I) : LipschitzWith J (fun x => v (t,x)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hV ⟨t,ht⟩)
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (fun x => v (t,x)) x‖ ≤ (H+1)*weight 1 A (4*r)
    rw [← norm_iteratedFDeriv_one]
    exact hv ⟨t,ht⟩ 0 le_rfl x 1
  have hMap : ∀ t ∈ I, ∀ x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x :=
    fun t _ x => ⟨(ray.maps t).apply_symm_apply x,(ray.maps t).symm_apply_apply x⟩
  have hXY := closedParticleFlow_odd_of_velocity_odd v X Y hLip
    (fun t ht x => (hParity ⟨t,ht⟩ x).2) ray.initial ray.regular.path_rate hMap
  refine ⟨?_,?_,fun t => hXY t t.property,?_⟩
  · rintro ⟨t,x⟩ ht
    change (u.v t (-x),(u.ρ t (-x))⁻¹) = (-u.v t x,(u.ρ t x)⁻¹)
    rw [(hParity ⟨t,ht.1⟩ x).1, (hParity ⟨t,ht.1⟩ x).2]
  · rintro ⟨t,x⟩ ht
    have hYs : ContDiff ℝ ∞ (fun y => Y (t,y)) :=
      contDiffOn_univ.mp (ray.smooth_inverse.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun y _ => ⟨ht.1,mem_univ y⟩))
    have hY := hYs.differentiable (by simp) x
    change (velocityJacobian Y (t,-x)).adjoint m₀ = (velocityJacobian Y (t,x)).adjoint m₀
    rw [velocityJacobian_reflection_of_odd_slice (fun y => (hXY t ht.1 y).2) hY]
  · rintro ⟨t,x⟩ ht
    change innerSL ℝ m₀ (Y (t,-x)) = -innerSL ℝ m₀ (Y (t,x))
    rw [(hXY t ht.1 x).2,map_neg]

set_option maxHeartbeats 15000000 in
/-- The leading profile already selected on the actual ray inherits
the evenness of its initial amplitude. Its odd angular factor then
gives the physical reflection of the same first profile. -/
theorem FirstOuterPacketLeadingProfilesOn.reflection_of_exact_seed
    {μ S ℓ K Tseed freq R G B : ℝ} {b N : ℕ} {u : Flow}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => u.v z.1 z.2)}
    (hT : S/μ ≤ Tseed) (hR : 0 < R)
    (state : FirstOuterSeedState true (S/μ) Tseed freq R G b u B)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hK : 0 ≤ K)
    {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (h : FirstOuterPacketLeadingProfilesOn ray (fun z => (u.ρ z.1 z.2)⁻¹) N a V) :
    let I := Icc (0:ℝ) (S/μ)
    let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    (∀ t ∈ I, Function.Even (fun x => a (t,x))) ∧
    (∀ w ∈ Ω, V 1 (soundProfileInputReflect w) = soundStateReflect (V 1 w)) := by
  intro I Ω
  let slab := I ×ˢ (univ : Set Space)
  let v (z : SpaceTime) := u.v z.1 z.2
  let X (z : SpaceTime) := ray.maps z.1 z.2
  let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
  let n₀ := EulerPacketCrossProduct.cross (axis 0) (axis 1)
  let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
  have hReflect := ray.closed_reflection_of_exact_seed hT hR state n₀
  have hEven (t : ℝ) (ht : t ∈ I) (x : Space) : m (t,-x) = m (t,x) :=
    hReflect.2.1 (t,x) ⟨ht,mem_univ x⟩
  have hOdd (t : ℝ) (ht : t ∈ I) (x : Space) : v (t,-x) = -v (t,x) :=
    (state.parent.parity ⟨t,ht.1,ht.2.trans hT⟩ x).2
  have hn₀ : n₀ ≠ 0 := by
    dsimp only [n₀]
    rw [first_outer_phase_normal_eq_axis_two]
    exact norm_pos_iff.mp (by simp [axis,PiLp.norm_single])
  have hm := ray.closed_material_phase n₀
  have hLaw := ray.leading_amplitude_material_equation hμ hℓ hℓ₁ hK h
  have hStarts : Function.Even (fun x => a (0,x)) := by
    intro x
    let t₀ : I := ⟨0,le_rfl,ray.time_pos.le⟩
    have hBall (r : ℝ) : -x ∈ Metric.closedBall (0:Space) r ↔ x ∈ Metric.closedBall (0:Space) r := by
      simp only [Metric.mem_closedBall,dist_zero_right,norm_neg]
    by_cases hx : x ∈ Metric.closedBall (0:Space) ℓ
    · have hLabel (y : Metric.closedBall (0:Space) ℓ) :
          a (0,y) = (μ*ray.data.amplitude*SpatialCutoff.χ₀ (ℓ⁻¹ • (y:Space))) • axis 1 := by
        simpa only [t₀,ray.initial,mul_zero,ray.amplitude_initial] using h.2.2.2.1 t₀ y
      change a (0,-x) = a (0,x)
      rw [hLabel ⟨-x,(hBall ℓ).2 hx⟩,hLabel ⟨x,hx⟩]
      simp only [smul_neg,SpatialCutoff.cutoff_even]
    · have hSub : Metric.closedBall (0:Space) (ℓ/2) ⊆ Metric.closedBall (0:Space) ℓ :=
        Metric.closedBall_subset_closedBall (by linarith only [hℓ])
      have hOutside := h.amplitude_zero_outside hℓ hℓ₁ t₀
      have hxSmall : x ∉ Metric.closedBall (0:Space) (ℓ/2) := fun z => hx (hSub z)
      have hnxSmall : -x ∉ Metric.closedBall (0:Space) (ℓ/2) := fun z => hxSmall ((hBall _).1 z)
      simpa only [t₀,ray.initial] using (hOutside (-x) hnxSmall).trans (hOutside x hxSmall).symm
  have hA := seedAmplitude_even_on_closedSlab (X := X) (v := v) (m := m) (a := a)
    ray.time_pos ray.smooth_velocity hm.2.1 h.2.2.1 (ray.smooth_forward.of_le (by simp))
    (fun t _ x => ⟨(ray.maps t).symm x,(ray.maps t).apply_symm_apply x⟩)
    (fun t ht x => ray.regular.path_rate ⟨t,ht⟩ x) hOdd hEven (hm.2.2.2.2.2.2 hn₀) hStarts
    (fun z hz => (hLaw z hz).2)
  refine ⟨hA,?_⟩
  rw [h.2.2.2.2.1]
  exact seedFirstProfile_reflect hA ℓ

end ChaplyginBlowup.Seed
