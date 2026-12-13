import ChaplyginBlowup.OuterSeedFirstRayPhysicalFlow
import ChaplyginBlowup.ClosedSlabFlowPhaseRate
import ChaplyginBlowup.ClosedSlabTraceCurrying
import ChaplyginBlowup.RayAmplitudePathSmooth
import ChaplyginBlowup.RayFirstAmplitudePaths
import ChaplyginBlowup.ParticleMaterialReadout
import ChaplyginBlowup.SpatialCutoff

/-! Localize the actual ray amplitude in the labels of the exact seed,
then read the localized amplitude at physical time in Eulerian space. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace EulerPacketMovingFrame
open scoped ContDiff NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

theorem first_outer_phase_normal_eq_axis_two : n₀ = axis 2 := by
  ext i
  fin_cases i <;> norm_num [EulerPacketCrossProduct.cross,cross_apply,axis,PiLp.single_apply,Pi.single_apply,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 1 by decide,show (0:Fin 3) ≠ 2 by decide,
    show (1:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 2 by decide]
  all_goals rfl

theorem amplitudeRhs_scale_matrix (s : ℝ) (A : Space →L[ℝ] Space) (m u : Space) :
    amplitudeRhs (s • A) m u = s • amplitudeRhs A m u := by
  simp only [amplitudeRhs,smul_apply,real_inner_smul_right,smul_add,smul_neg,smul_smul]
  congr 2
  ring

set_option maxHeartbeats 25000000 in
/-- The physical amplitude uses precisely the slow amplitude of the
geometric comparison on the label ball, with the original cutoff
and its positive normalization. -/
theorem FirstOuterRayPhysicalFlow.exists_packet_amplitude
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := ray.maps z.1 z.2
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
    let D := ray.data
    let α := D.amplitude
    let χ (y : Space) := μ*α*SpatialCutoff.χ₀ (ℓ⁻¹ • y)
    ∃ (U : Space → Trace T Space) (a : SpaceTime → Space),
      0 < α ∧ α*D.targetSize = ℓ*D.hchild ∧
      ContDiff ℝ ∞ U ∧ ContDiffOn ℝ ∞ a slab ∧
      (∀ (t : I) (y : Metric.closedBall (0:Space) ℓ), U y t = D.w y (μ*t)) ∧
      (∀ (t : I) y, a (t,X (t,y)) = χ y • U y t) ∧
      (∀ t : I, tsupport (fun x => a (t,x)) ⊆
        (ray.maps t : Space → Space) '' Metric.closedBall (0:Space) (ℓ/2)) ∧
      ∀ z ∈ slab, ⟪m z,a z⟫_ℝ = 0 ∧
        fderivWithin ℝ a slab z (1,v z) = amplitudeRhs (velocityJacobian v z) (m z) (a z) := by
  intro T I slab X Y m D α χ
  have hT : 0 < T := ray.time_pos
  have hScale : μ*T = S := by dsimp only [T]; field_simp
  have hSlow (t : I) : μ*(t:ℝ) ∈ D.S := by
    rw [ray.window]
    exact ⟨mul_nonneg hμ.le t.property.1,(mul_le_mul_of_nonneg_left t.property.2 hμ.le).trans_eq hScale⟩
  have hNormn : ‖n₀‖ = 1 := by rw [first_outer_phase_normal_eq_axis_two]; simp [axis,PiLp.norm_single]
  have hn₀ : n₀ ≠ 0 := norm_pos_iff.mp (by rw [hNormn]; norm_num)
  obtain ⟨_,hm,_,_,hmOnFlow,_,hne⟩ := ray.closed_material_phase n₀
  have hXl : ContDiffOn ℝ ∞ (flowLift X) slab :=
    contDiffOn_fst.prodMk ray.smooth_forward
  have hMapX : MapsTo (flowLift X) slab slab := fun _ hz => ⟨hz.1,mem_univ _⟩
  let M₀ (z : SpaceTime) := velocityJacobian v (flowLift X z)
  let m₁ (z : SpaceTime) := m (flowLift X z)
  obtain ⟨M,hM,hMRead⟩ := exists_smooth_closedTrace_of_joint hT isOpen_univ M₀
    ((closedSlab_spatialJacobian_time_derivative hT ray.smooth_velocity).1.comp hXl hMapX)
  obtain ⟨N,hN,hNRead⟩ := exists_smooth_closedTrace_of_joint hT isOpen_univ m₁ (hm.comp hXl hMapX)
  have hMR (y : Space) (t : I) : M y t = M₀ (t,y) := hMRead y (mem_univ y) t
  have hNR (y : Space) (t : I) : N y t = transportedPhaseCovector X n₀ (t,y) :=
    (hNRead y (mem_univ y) t).trans (hmOnFlow t y)
  have hN₀ (y : Space) (t : I) : N y t ≠ 0 := by
    rw [hNRead y (mem_univ y) t]
    exact hne hn₀ _ ⟨t.property,mem_univ _⟩
  have hND (y : Space) (t : I) :
      HasDerivWithinAt (traceExtension hT.le (N y)) (-((M y t).adjoint (N y t))) I t := by
    rw [hMR,hNR]
    refine (ray.regular.phase_rate hT.le n₀ y t).congr_of_mem ?_ t.property
    intro s hs
    simpa only [traceExtension,projIcc_of_mem hT.le hs] using hNR y ⟨s,hs⟩
  have hOrth (y : Space) : ⟪N y (leftEndpoint hT.le),axis 1⟫_ℝ = 0 := by
    rw [hNR]
    change ⟪transportedPhaseCovector X n₀ (0,y),axis 1⟫_ℝ = 0
    rw [transportedPhaseCovector_initial (X := X) (fun x => ray.initial x),first_outer_phase_normal_eq_axis_two,
      real_inner_comm,Newtonian.inner_axis]
    simp [axis]
  obtain ⟨U,hU,hU₀,_,hURate⟩ := exists_firstAmplitude_paths hT.le (contDiffOn_univ.mp hM)
    (contDiffOn_univ.mp hN) hN₀ hND (contDiff_const (c := axis 1)) hOrth
  have hMJ : ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (M z.2) z.1) slab := by
    apply ((closedSlab_spatialJacobian_time_derivative hT ray.smooth_velocity).1.comp hXl hMapX).congr
    intro z hz
    change traceExtension hT.le (M z.2) z.1 = M₀ (z.1,z.2)
    simpa only [traceExtension,projIcc_of_mem hT.le hz.1] using hMR z.2 ⟨z.1,hz.1⟩
  have hNJ : ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (N z.2) z.1) slab := by
    apply (hm.comp hXl hMapX).congr
    intro z hz
    change traceExtension hT.le (N z.2) z.1 = m₁ (z.1,z.2)
    simpa only [traceExtension,projIcc_of_mem hT.le hz.1] using hNRead z.2 (mem_univ _) ⟨z.1,hz.1⟩
  have hUJ := amplitudePath_smoothOn hT (contDiffOn_univ.mp hM) (contDiffOn_univ.mp hN)
    hN₀ (contDiff_const (c := axis 1)) (F := fun _ => 0) contDiff_const hU₀
    (fun y t => by simpa only [ContinuousMap.zero_apply,add_zero] using (hURate y t).2)
    hMJ hNJ (by simpa only [traceExtension,ContinuousMap.zero_apply] using
      (contDiffOn_const (c := (0:Space)) (s := slab)))
  obtain ⟨B,_,hBR⟩ := exists_amplitudeCoefficient_paths (contDiffOn_univ.mp hM) (contDiffOn_univ.mp hN) hN₀
  have hSame (y : Metric.closedBall (0:Space) ℓ) (t : I) : U y t = D.w y (μ*t) := by
    let W := traceExtension hT.le (U y)
    let u (s : ℝ) := D.w y (μ*s)
    let b (s : SpaceTime) := B y (projIcc 0 T hT.le s.1) s.2
    have hLip (s : ℝ) (_ : s ∈ I) : LipschitzWith ‖B y‖₊ (fun x => b (s,x)) :=
      (B y (projIcc 0 T hT.le s)).lipschitz.weaken (NNReal.coe_le_coe.mp ((B y).norm_coe_le_norm _))
    have hStart : W 0 = u 0 := by
      have hL : projIcc 0 T hT.le (0:ℝ) = leftEndpoint hT.le :=
        projIcc_of_mem hT.le (leftEndpoint hT.le).property
      change U y (projIcc 0 T hT.le 0) = D.w y (μ*0)
      rw [hL,mul_zero]
      exact (hU₀ (y:Space)).trans (ray.amplitude_initial y).symm
    have hw (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt W (b (s,W s)) I s := by
      simpa only [b,W,traceExtension,projIcc_of_mem hT.le hs,hBR] using (hURate y ⟨s,hs⟩).2
    have hu (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt u (b (s,u s)) I s := by
      let t : I := ⟨s,hs⟩
      have hTime : HasDerivWithinAt (fun q : ℝ => μ*q) μ I s := by
        simpa only [id_eq,mul_one] using ((hasDerivAt_id s).const_mul μ).hasDerivWithinAt (s := I)
      have hD := (D.velocity_equation y (μ*s) (hSlow t)).scomp s hTime (fun q hq => hSlow ⟨q,hq⟩)
      have hN' : N y t = D.r y (μ*s) := (hNR y t).trans (ray.phaseNormal t y).symm
      have hM' : M y t = μ • D.M y (μ*s) := (hMR y t).trans (ray.gradient t y)
      have he : b (s,u s) = μ • amplitudeRhs (D.M y (μ*s)) (D.r y (μ*s)) (u s) := by
        change B y (projIcc 0 T hT.le s) (u s) = _
        rw [show projIcc 0 T hT.le s = t from projIcc_of_mem hT.le hs,hBR,hM',hN',
          amplitudeRhs_scale_matrix]
      exact he.symm ▸ hD
    have hEq := Acoustic.eqOn_closedParticlePaths_of_same_velocity b hLip hStart hw hu t.property
    simpa only [W,u,traceExtension,projIcc_of_mem hT.le t.property,Subtype.coe_eta] using hEq
  let a (z : SpaceTime) := χ (Y z) • traceExtension hT.le (U (Y z)) z.1
  have hYS : MapsTo (flowLift Y) slab slab := fun _ hz => ⟨hz.1,mem_univ _⟩
  have hχ : ContDiff ℝ ∞ χ :=
    contDiff_const.mul (SpatialCutoff.cutoff_gevrey.smooth.comp (contDiff_id.const_smul ℓ⁻¹))
  have ha : ContDiffOn ℝ ∞ a slab :=
    (hχ.comp_contDiffOn ray.smooth_inverse).smul (hUJ.comp
      (contDiffOn_fst.prodMk ray.smooth_inverse) hYS)
  have hYX (t : ℝ) (y : Space) : Y (t,X (t,y)) = y := (ray.maps t).symm_apply_apply y
  have hXY (t : ℝ) (x : Space) : X (t,Y (t,x)) = x := (ray.maps t).apply_symm_apply x
  have hAt (t : I) y : a (t,X (t,y)) = χ y • U y t := by
    simp only [a,hYX,traceExtension,projIcc_of_mem hT.le t.property,Subtype.coe_eta]
  obtain ⟨F,F₁,Z,Z₁,hGeom⟩ := ray.geometry
  have hα : α*D.targetSize = ℓ*D.hchild := by
    have h := hGeom.amplitude_normalization
    rw [ray.amplitude_radius] at h
    exact h
  have hαpos : 0 < α := by
    by_contra! nonpos
    have h := mul_nonpos_of_nonpos_of_nonneg nonpos hGeom.target_positive.le
    rw [hα] at h
    exact (mul_pos hℓ ray.height_pos).not_ge h
  refine ⟨U,a,hαpos,hα,hU,ha,fun t y => hSame y t,hAt,?_,?_⟩
  · intro t
    have hClosed : IsClosed ((ray.maps t : Space → Space) '' Metric.closedBall (0:Space) (ℓ/2)) :=
      ((isCompact_closedBall _ _).image (ray.maps t).continuous).isClosed
    apply closure_minimal _ hClosed
    intro x hx
    let y := Y (t,x)
    have hEq : X (t,y) = x := hXY t x
    have hX : a (t,x) ≠ 0 := hx
    have hχne : SpatialCutoff.χ₀ (ℓ⁻¹ • y) ≠ 0 := by
      intro h0
      apply hX
      rw [← hEq,hAt,show χ y = 0 by simp only [χ,h0,mul_zero],zero_smul]
    have hY : ‖y‖ ≤ ℓ/2 := by
      have hSmall := lt_of_not_ge (fun h => hχne (SpatialCutoff.cutoff_zero h))
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le),← div_eq_inv_mul] at hSmall
      have := (div_lt_iff₀ hℓ).mp hSmall
      linarith only [this,hℓ]
    exact ⟨y,(by simpa only [Metric.mem_closedBall,dist_zero_right] using hY),hEq⟩
  · have hRhs : ∀ (t : I) y, HasDerivWithinAt (fun s => a (s,X (s,y)))
        (amplitudeRhs (velocityJacobian v (flowLift X (t,y))) (m (flowLift X (t,y))) (a (t,X (t,y))))
        I (t:ℝ) := by
      intro t y
      have hd := ((hURate y t).2.const_smul (χ y))
      have he : (χ y) • amplitudeRhs (M y t) (N y t) (U y t) =
          amplitudeRhs (velocityJacobian v (flowLift X (t,y))) (m (flowLift X (t,y))) (a (t,X (t,y))) := by
        rw [hMR y t,hNRead y (mem_univ y) t,hAt t y]
        simp only [amplitudeRhs,map_smul,real_inner_smul_right,smul_add,smul_neg,smul_smul]
        congr 2
        ring
      rw [he] at hd
      refine hd.congr_of_mem ?_ t.property
      intro s hs
      change a (s,X (s,y)) = χ y • traceExtension hT.le (U y) s
      simpa only [traceExtension,projIcc_of_mem hT.le hs] using hAt ⟨s,hs⟩ y
    have hmRead := fderivWithin_material_of_particle_readout hT (X := X) (v := v)
      (A := a) (F := fun z => amplitudeRhs (velocityJacobian v z) (m z) (a z))
      (ha.of_le (by simp)) (fun t _ => (ray.maps t).surjective)
      (fun t ht y => ray.regular.path_rate ⟨t,ht⟩ y) (fun t ht y => hRhs ⟨t,ht⟩ y)
    intro z hz
    refine ⟨?_,hmRead z hz⟩
    let t : I := ⟨z.1,hz.1⟩
    let y := Y z
    have he : (t.1,X (t,y)) = z := Prod.ext rfl (hXY z.1 z.2)
    have hn : N y t = m z := by
      rw [hNRead y (mem_univ y) t]
      exact congrArg m he
    rw [← he,hAt,real_inner_smul_right,he,← hn,(hURate y t).1,mul_zero]

end ChaplyginBlowup.Seed
