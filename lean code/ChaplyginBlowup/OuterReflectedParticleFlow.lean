import ChaplyginBlowup.OuterClosedCoefficientReflection
import ChaplyginBlowup.OuterReflectedCoefficientBounds
import ChaplyginBlowup.OuterLocalizedClosedParticleFlow
import ChaplyginBlowup.ReanchoredFiniteParticleFlow
import ChaplyginBlowup.CompactSlabBoundedTraces

/-! Select the actual ODE on the reflected velocity. Spatial localization
is used only to verify joint regularity. The selected particle maps and
the energy equation use the original velocity at all closed slab times. -/
noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology NNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 3000000 in
private theorem compact_reflected_particle_paths {T : ℝ} (hT : 0 < T)
    {v : SpaceTime → Space} (smooth : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ univ))
    {K : Set Space} (compact : IsCompact K) (off : ∀ t ∈ Icc 0 T, ∀ x ∉ K, v (t,x) = 0) :
    let e := T/8
    let U := Ioo (-e) (T+e) ×ˢ (univ : Set Space)
    let w := closedTimeReflection hT v
    ∃ (Z : SpaceTime → Space) (k : ℝ≥0), Continuous Z ∧ ContDiffOn ℝ 2 Z U ∧
      (∀ x, Z (0,x) = x) ∧ (∀ t ∈ Ioo (-e) (T+e), ∀ x, HasDerivAt (fun q => Z (q,x)) (w (t,Z (t,x))) t) ∧
      ∀ t ∈ Ioo (-e) (T+e), LipschitzWith k (fun x => w (t,x)) := by
  intro e U w
  let L := T+2*e
  let I := Icc (0:ℝ) L
  let S := I ×ˢ (univ : Set Space)
  have he : 0 < e := by dsimp only [e]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  let anchor : I := ⟨e,he.le,by change e ≤ T+2*e; linarith⟩
  let b (z : SpaceTime) := w (z.1-e,z.2)
  have slice (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (fun x : Space => v (t,x)) :=
    contDiffOn_univ.mp (smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht,mem_univ _⟩))
  have bs (t : I) : ContDiff ℝ ∞ (fun x : Space => b (t,x)) :=
    closedTimeReflection_spatial_smooth hT (f := v) slice ((t:ℝ)-e)
  obtain ⟨F,rep⟩ := Seed.exists_compactSlab_orderedBoundedTraces hT compact smooth off
  have words (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => b (t,x)) :=
    closedTimeReflection_spatial_traces hT (f := v) (n := n) slice (fun l _ => ⟨F l,(F l).continuous,rep l⟩)
      (fun t => (t:ℝ)-e) (continuous_subtype_val.sub continuous_const)
  obtain ⟨A,read⟩ := exists_smoothTimeField_of_spatial_trace _ bs words
  have maps : MapsTo (fun z : SpaceTime => (z.1-e,z.2)) S (Ioo (-(T/4)) (T+T/4) ×ˢ univ) := by
    intro z hz
    have ht : z.1 ∈ Icc 0 (T+2*(T/8)) := hz.1
    exact ⟨⟨by dsimp only [e]; linarith only [ht.1,hT],by dsimp only [e]; linarith only [ht.2,hT]⟩,mem_univ _⟩
  have sb : ContDiffOn ℝ 1 b S := ((contDiffOn_closedTimeReflection hT smooth).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).comp
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn maps
  have eqv (z : SpaceTime) (hz : z ∈ S) : A.field (projIcc 0 L hL.le z.1) z.2 = b z := by
    rw [projIcc_of_mem hL.le hz.1]
    exact read ⟨z.1,hz.1⟩ z.2
  obtain ⟨Φ,cX,_,init,ode,sX,_,_⟩ := exists_contDiffTwo_particleFlow_with_anchor hL A anchor (sb.congr eqv)
  let Z (z : SpaceTime) := Φ (z.1+e) z.2
  let k := ‖A.derivative.field‖₊
  have mem (t : ℝ) (ht : t ∈ Ioo (-e) (T+e)) : t+e ∈ I :=
    ⟨by linarith [ht.1],by dsimp only [L]; linarith [ht.2]⟩
  have shift : ContDiff ℝ 2 (fun z : SpaceTime => (z.1+e,z.2)) := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  refine ⟨Z,k,cX.comp shift.continuous,sX.comp shift.contDiffOn (fun z hz => ⟨mem _ hz.1,mem_univ _⟩),?_,?_,?_⟩
  · intro x
    change Φ (0+e) x = x
    rw [zero_add]; exact init x
  · intro t ht x
    have d := (ode (t+e) x).scomp t ((hasDerivAt_id' t).add_const e)
    have eq := eqv (t+e,Z (t,x)) ⟨mem t ht,mem_univ _⟩
    simpa only [Function.comp_def,one_smul,eq,b,add_sub_cancel_right,Z] using d
  · intro t ht
    let s : I := ⟨t+e,mem t ht⟩
    have same : (fun x => w (t,x)) = (A.field s : Space → Space) := by
      funext x
      simpa only [s,b,add_sub_cancel_right] using (read s x).symm
    rw [same]
    apply lipschitzWith_of_nnnorm_fderiv_le ((A.smooth s).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (A.field s : Space → Space) x‖ ≤ ‖A.derivative.field‖
    rw [← A.derivativeField_eq]
    exact ((A.derivative.field s).norm_coe_le_norm x).trans (A.derivative.field.norm_coe_le_norm s)

private theorem reflection_cutoff {T : ℝ} (hT : 0 < T) (v : SpaceTime → Space) (R : ℝ) (z : SpaceTime) :
    closedTimeReflection hT (fun y => outerCutoff R y.2 • v y) z =
      outerCutoff R z.2 • closedTimeReflection hT v z := by
  simp only [closedTimeReflection,smul_add,smul_sub]
  rw [smul_comm (3:ℝ) (outerCutoff R z.2),smul_comm (3:ℝ) (outerCutoff R z.2)]

set_option maxHeartbeats 3000000 in
/-- The reflected velocity has a single globally initialized particle
family. Across both time faces the forward map is jointly C²; on the
physical cylinder both original maps have their one-sided smooth jets. -/
theorem exists_particle_flow_of_reflected_closed_velocity {T : ℝ} (hT : 0 < T)
    (v : SpaceTime → Space) (V K : ℝ≥0) :
    let S := Icc 0 T ×ˢ (univ : Set Space)
    let e := T/8
    let O := Ioo (-e) (T+e) ×ˢ (univ : Set Space)
    let w := closedTimeReflection hT v
    ContDiffOn ℝ ∞ v S → (∀ t ∈ Icc 0 T, ∀ x, ‖v (t,x)‖ ≤ V) →
    (∀ t ∈ Icc 0 T, ∀ x, ‖velocityJacobian v (t,x)‖ ≤ K) →
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      Continuous X ∧ Continuous Y ∧ ContDiffOn ℝ 2 X O ∧ ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
      (∀ x, X (0,x) = x) ∧ EqOn (directional (1,0) X) (w ∘ flowLift X) O ∧
      ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun q => X (q,x)) (v (t,X (t,x))) (Icc 0 T) t := by
  intro S e O w smooth speed grad
  have he : 0 < e := by dsimp only [e]; positivity
  have slice (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (fun x : Space => v (t,x)) :=
    contDiffOn_univ.mp (smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht,mem_univ _⟩))
  have cap := closedTimeReflection_spatial_caps hT (f := v) (fun t ht => (slice t ht).differentiable (by simp))
    (fun t ht x => And.intro (speed t ht x) (grad t ht x))
  have lip (t : ℝ) : LipschitzWith (7*K) (fun x => w (t,x)) :=
    lipschitzWith_of_nnnorm_fderiv_le ((closedTimeReflection_spatial_smooth hT (f := v) slice t).differentiable (by simp))
      (fun x => NNReal.coe_le_coe.mp (by change ‖fderiv ℝ (fun y => w (t,y)) x‖ ≤ (↑(7*K:ℝ≥0):ℝ); simpa only [NNReal.coe_mul,NNReal.coe_ofNat,w] using (cap t x).2))
  obtain ⟨G,start,ode,comp,distortion,_⟩ := exists_particleFlow (v := fun t x => w (t,x))
    (continuous_closedTimeReflection hT smooth.continuousOn) lip
  have cj := continuous_particleFlow_of_bounded_speed (M := (7*(V:ℝ))) (fun t x => (cap t x).1) G start ode comp distortion
  have slices (t s : ℝ) : Continuous (G t s) := cj.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  let H := particleFlowHomeomorph G start comp slices
  let Φ (t : ℝ) := H t 0
  let X (z : SpaceTime) := Φ z.1 z.2
  have cX : Continuous X := cj.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have cY : Continuous (fun z : SpaceTime => (Φ z.1).symm z.2) := cj.comp (continuous_const.prodMk continuous_id)
  have rate (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      HasDerivWithinAt (fun q => X (q,x)) (v (t,X (t,x))) (Icc 0 T) t := by
    have eq := closedTimeReflection_eqOn hT v (show (t,X (t,x)) ∈ S from ⟨ht,mem_univ _⟩)
    exact eq ▸ (ode t 0 x).hasDerivWithinAt
  obtain ⟨Ψ,_,_,sf,sb,_,_,_,unique⟩ := exists_smooth_closed_particle_flow_of_velocity hT v V K smooth speed grad
  have identical := unique Φ (start 0) rate
  have smoothX : ContDiffOn ℝ ∞ X S := sf.congr (fun z hz => congrArg (fun h : Space ≃ₜ Space => h z.2) (identical hz.1))
  have smoothY : ContDiffOn ℝ ∞ (fun z : SpaceTime => (Φ z.1).symm z.2) S :=
    sb.congr (fun z hz => congrArg (fun h : Space ≃ₜ Space => h.symm z.2) (identical hz.1))
  let M := (7*(V:ℝ))*(T+e)
  have travel (t : ℝ) (ht : t ∈ Icc (-e) (T+e)) (x : Space) : dist (X (t,x)) x ≤ M := by
    have move := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q _ => (ode q 0 x).hasDerivWithinAt (s := univ)) (fun q _ => (cap q (G q 0 x)).1)
      (mem_univ (0:ℝ)) (mem_univ t)
    change dist (G t 0 x) x ≤ _
    rw [dist_eq_norm]
    have h := move
    rw [start] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs,sub_zero,abs_le]; constructor <;> linarith [ht.1,ht.2])
      (by positivity))
  have joint : ContDiffOn ℝ 2 X O := by
    intro z hz
    let R := ‖z.2‖+1+M
    have hR : 0 < R := by dsimp only [R,M]; positivity
    let cut (y : SpaceTime) := outerCutoff R y.2 • v y
    have scut : ContDiffOn ℝ ∞ cut S := ((outerCutoff_smooth R).comp contDiff_snd).contDiffOn.smul smooth
    have off (t : ℝ) (_ : t ∈ Icc 0 T) (x : Space) (hx : x ∉ tsupport (outerCutoff R)) : cut (t,x) = 0 := by
      change outerCutoff R x • v (t,x) = 0
      rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
    obtain ⟨Z,k,cZ,sZ,init,zODE,zLip⟩ := compact_reflected_particle_paths hT scut (outerCutoff_compact hR) off
    let B := {q : SpaceTime | ‖q.2‖ < ‖z.2‖+1}
    have openB : IsOpen B := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    have here : z ∈ B := by change ‖z.2‖ < ‖z.2‖+1; linarith
    have eqn : EqOn X Z (O ∩ B) := by
      intro q hq
      let f (t : ℝ) := X (t,q.2)
      let g (t : ℝ) := Z (t,q.2)
      let vcut := closedTimeReflection hT cut
      have inside (t : ℝ) (ht : t ∈ Ioo (-e) (T+e)) : vcut (t,f t) = w (t,f t) := by
        rw [show vcut (t,f t) = _ from reflection_cutoff hT v R (t,f t),outerCutoff_inner hR,one_smul]
        have bound := norm_le_norm_add_const_of_dist_le (travel t (Ioo_subset_Icc_self ht) q.2)
        have label : ‖q.2‖ < ‖z.2‖+1 := hq.2
        dsimp only [f,R]; linarith
      have eq := ODE_solution_unique_of_mem_Icc (v := fun t x => vcut (t,x)) (s := fun _ => univ)
        (fun t ht => (zLip t ht).lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-e) (T+e) from ⟨by linarith,by linarith⟩)
        ((cX.comp (continuous_id.prodMk continuous_const)).continuousOn : ContinuousOn f _)
        (fun t ht => inside t ht ▸ ode t 0 q.2) (fun _ _ => mem_univ _)
        ((cZ.comp (continuous_id.prodMk continuous_const)).continuousOn : ContinuousOn g _)
        (fun t ht => zODE t ht q.2) (fun _ _ => mem_univ _)
        ((start 0 q.2).trans (init q.2).symm)
      exact eq (Ioo_subset_Icc_self hq.1.1)
    have near : X =ᶠ[𝓝 z] Z := by
      filter_upwards [((isOpen_Ioo.prod isOpen_univ).inter openB).mem_nhds (show z ∈ O ∩ B from ⟨hz,here⟩)] with q hq using eqn hq
    exact (sZ z hz).congr_of_eventuallyEq_of_mem (near.filter_mono inf_le_left) hz
  refine ⟨Φ,cX,cY,joint,smoothX,smoothY,start 0,?_,rate⟩
  intro z hz
  exact (hasDerivAt_timeSlice ((joint.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)).differentiableAt
    (by norm_num))).unique (ode z.1 0 z.2)

end ChaplyginBlowup.Acoustic
