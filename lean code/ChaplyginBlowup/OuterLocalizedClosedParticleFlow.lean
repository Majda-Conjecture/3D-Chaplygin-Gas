import ChaplyginBlowup.OuterClosedParticleEvolution
import ChaplyginBlowup.ClosedPhysicalParticleFlowPaths
import ChaplyginBlowup.CompactSlabPhysicalL2Jets
import ChaplyginBlowup.SpatialCoefficientTraceContinuity
import ChaplyginBlowup.ParticleForwardJointSmooth
import ChaplyginBlowup.ParticleInverseJointSmooth
import ChaplyginBlowup.ParticleFlowContDiffTwo
import ChaplyginBlowup.ExteriorCutoff

/-! Localize the velocity on the region traversed by each bounded set of
labels. A compactly supported velocity supplies smooth path jets there.
Uniqueness identifies those paths with the initialized, uncut evolution. -/
noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal Topology

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

private theorem smooth_compact_particle_paths {T : ℝ} (hT : 0 < T) {v : SpaceTime → Space}
    {K : Set Space} (compact : IsCompact K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ v S → (∀ t ∈ I, ∀ x ∉ K, v (t,x) = 0) →
    ∃ (Z : SpaceTime → Space) (L : ℝ≥0), ContDiffOn ℝ ∞ Z S ∧
      (∀ x, Z (0,x) = x) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun r => Z (r,x)) (v (t,Z (t,x))) I t) ∧
      ∀ t ∈ I, LipschitzWith L (fun x => v (t,x)) := by
  intro I S smooth off
  have slice (t : I) : ContDiff ℝ ∞ (fun x : Space => v (t,x)) :=
    contDiffOn_univ.mp (smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  obtain ⟨jets,read,spatial,_⟩ := Seed.exists_compactSlab_physicalL2Jets hT compact smooth off
  have words (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => v (t,x)) :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (le_refl (n+2)) (jets 0) _
      slice (spatial 0 (n+2)) (read 0 [])
  obtain ⟨A,rep⟩ := exists_smoothTimeField_of_spatial_trace _ slice words
  obtain ⟨G,P,start,ode,_,_,_,paths,atTime,integral⟩ := exists_smooth_particleFlowPaths hT.le A
  let L := ‖A.derivative.field‖₊
  have eqv (z : SpaceTime) (hz : z ∈ S) : A.field (projIcc 0 T hT.le z.1) z.2 = v z := by
    rw [projIcc_of_mem hT.le hz.1]
    exact rep ⟨z.1,hz.1⟩ z.2
  have sv := smoothParticleForward_contDiffOn hT A paths integral (smooth.congr eqv) []
  refine ⟨fun z => G z.1 0 z.2,L,sv.congr ?_,start 0,?_,?_⟩
  · intro z hz
    change G z.1 0 z.2 = P z.2 (projIcc 0 T hT.le z.1)
    rw [projIcc_of_mem hT.le hz.1]
    exact (atTime z.2 ⟨z.1,hz.1⟩).symm
  · intro t ht x
    exact eqv (t,G t 0 x) ⟨ht,mem_univ _⟩ ▸ (ode t 0 x).hasDerivWithinAt
  · intro t ht
    let s : I := ⟨t,ht⟩
    rw [show (fun x => v (t,x)) = (A.field s : Space → Space) from (funext (rep s)).symm]
    apply lipschitzWith_of_nnnorm_fderiv_le ((A.smooth s).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (A.field s : Space → Space) x‖ ≤ ‖A.derivative.field‖
    rw [← A.derivativeField_eq]
    exact ((A.derivative.field s).norm_coe_le_norm x).trans (A.derivative.field.norm_coe_le_norm s)

/-- A bounded-speed flow solving the original one-sided particle equation is
jointly smooth up to both time faces. Only the spatially localized velocity
is put in all global Sobolev spaces. -/
theorem closed_particle_forward_smooth_of_bounded_travel {T : ℝ} (hT : 0 < T)
    {v X : SpaceTime → Space} (M : ℝ≥0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ v S → (∀ x, X (0,x) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun r => X (r,x)) (v (t,X (t,x))) I t) →
    (∀ t ∈ I, ∀ x, dist (X (t,x)) x ≤ M) → ContDiffOn ℝ ∞ X S := by
  intro I S smooth start ode travel z hz
  let R := ‖z.2‖+1+(M:ℝ)
  have hR : 0 < R := by dsimp only [R]; positivity
  let cut (q : SpaceTime) := outerCutoff R q.2 • v q
  have cutSmooth : ContDiffOn ℝ ∞ cut S :=
    ((outerCutoff_smooth R).comp contDiff_snd).contDiffOn.smul smooth
  have cutOff (t : ℝ) (_ : t ∈ I) (x : Space) (hx : x ∉ tsupport (outerCutoff R)) : cut (t,x) = 0 := by
    have zero := image_eq_zero_of_notMem_tsupport hx
    change outerCutoff R x • v (t,x) = 0
    rw [zero,zero_smul]
  obtain ⟨Z,L,hZ,zStart,zODE,zLip⟩ :=
    smooth_compact_particle_paths hT (outerCutoff_compact hR) cutSmooth cutOff
  let B := {q : SpaceTime | ‖q.2‖ < ‖z.2‖+1}
  have here : z ∈ S ∩ B := ⟨hz,by change ‖z.2‖ < ‖z.2‖+1; linarith⟩
  have equal : EqOn X Z (S ∩ B) := by
    intro q hq
    have inside (t : ℝ) (ht : t ∈ I) : cut (t,X (t,q.2)) = v (t,X (t,q.2)) := by
      have bound := norm_le_norm_add_const_of_dist_le (travel t ht q.2)
      have label : ‖q.2‖ < ‖z.2‖+1 := hq.2
      have radius : ‖X (t,q.2)‖ ≤ R := by dsimp only [R]; linarith
      change outerCutoff R (X (t,q.2)) • v (t,X (t,q.2)) = v (t,X (t,q.2))
      rw [outerCutoff_inner hR radius,one_smul]
    have rate (t : ℝ) (ht : t ∈ I) := (ode t ht q.2)
    have agree := eqOn_closedParticlePaths_of_same_velocity cut zLip
      ((start q.2).trans (zStart q.2).symm)
      (fun t ht => (inside t ht).symm ▸ rate t ht) (fun t ht => zODE t ht q.2)
    exact agree hq.1.1
  have localSet : S ∩ B ∈ 𝓝[S] z := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds here.2))
  exact ((hZ z hz).congr_mono equal inter_subset_left (equal here)).mono_of_mem_nhdsWithin localSet

/-- From a one-sided smooth velocity with bounded speed and bounded first
spatial derivative choose its actual forward and inverse particle maps.
They are jointly smooth on the closed cylinder and coincide there with
any initialized homeomorphism family solving the same path equation. -/
theorem exists_smooth_closed_particle_flow_of_velocity {T : ℝ} (hT : 0 < T)
    (v : SpaceTime → Space) (V K : ℝ≥0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ v S → (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ V) →
    (∀ t ∈ I, ∀ x, ‖velocityJacobian v (t,x)‖ ≤ K) →
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      Continuous X ∧ Continuous Y ∧ ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
      (∀ x, X (0,x) = x) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun q => X (q,x)) (v (t,X (t,x))) I t) ∧
      (∀ t ∈ I, ∀ x, IsUnit (velocityJacobian X (t,x))) ∧
      ∀ Ψ : ℝ → Space ≃ₜ Space, (∀ x, Ψ 0 x = x) →
        (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun q => Ψ q x) (v (t,Ψ t x)) I t) → EqOn Ψ Φ I := by
  intro I S smooth speed grad
  have lip (t : ℝ) (ht : t ∈ I) : LipschitzWith K (fun x => v (t,x)) := by
    have slice := contDiffOn_univ.mp (smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht,mem_univ _⟩))
    exact lipschitzWith_of_nnnorm_fderiv_le (slice.differentiable (by simp))
      (fun x => NNReal.coe_le_coe.mp (grad t ht x))
  obtain ⟨G,joint,inverse,start,comp,ode,travel,distortion⟩ :=
    exists_closed_particle_evolution hT.le v V K smooth.continuousOn speed lip
  let X (z : SpaceTime) := G z.1 0 z.2
  have forward := closed_particle_forward_smooth_of_bounded_travel (X := X) hT (V*⟨T,hT.le⟩)
    smooth (start 0) (fun t ht x => ode t ht 0 x) (by
      intro t ht x
      change dist (G t 0 x) x ≤ (V:ℝ)*T
      exact (travel t 0 x).trans (mul_le_mul_of_nonneg_left
          (by simpa only [sub_zero,abs_of_nonneg ht.1] using ht.2 : |t-0| ≤ T) V.coe_nonneg))
  have slice (t : ℝ) (ht : t ∈ I) : ContDiff ℝ ∞ (G t 0 : Space → Space) :=
    contDiffOn_univ.mp (forward.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht,mem_univ _⟩))
  have unit (t : ℝ) (ht : t ∈ I) (x : Space) : IsUnit (velocityJacobian X (t,x)) := by
    have anti : AntilipschitzWith ⟨Real.exp (K*|0-t|),(Real.exp_pos _).le⟩ (G t 0) := by
      apply antilipschitzWith_iff_le_mul_dist.mpr
      intro a b
      have h := (distortion 0 t).dist_le_mul (G t 0 a) (G t 0 b)
      rwa [comp,comp,start,start] at h
    exact (jacobian_isUnit_of_antilipschitz ((slice t ht).differentiable (by simp) x) anti).1
  classical
  let F (t : ℝ) (x : Space) : Space ≃L[ℝ] Space := if ht : t ∈ I then
      ContinuousLinearEquiv.unitsEquiv ℝ Space (unit t ht x).unit else ContinuousLinearEquiv.refl ℝ Space
  have space (t : ℝ) (ht : t ∈ I) (x : Space) :
      HasFDerivAt (G t 0 : Space → Space) (F t x : Space →L[ℝ] Space) x := by
    have e : (F t x : Space →L[ℝ] Space) = velocityJacobian X (t,x) := by
      simp only [F,dif_pos ht]
      exact (unit t ht x).unit_spec
    rw [e]
    exact ((slice t ht).differentiable (by simp) x).hasFDerivAt
  have backward := particleInverse_contDiffOn hT (fun t s x => G t s x) (fun t x => v (t,x)) F
    start comp joint (fun t ht x => ode t ht 0 x) space smooth.continuousOn forward
  have yEq : (fun z : SpaceTime => (G z.1 0).symm z.2) = fun z => G 0 z.1 z.2 :=
    funext fun z => inverse z.1 0 z.2
  refine ⟨fun t => G t 0,joint.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
    yEq ▸ joint.comp (continuous_const.prodMk continuous_id),forward,yEq ▸ backward,start 0,
    fun t ht x => ode t ht 0 x,unit,?_⟩
  intro Ψ init rate t ht
  apply Homeomorph.ext
  intro x
  exact eqOn_closedParticlePaths_of_same_velocity v lip ((init x).trans (start 0 x).symm)
    (fun q hq => rate q hq x) (fun q hq => ode q hq 0 x) ht

end ChaplyginBlowup.Acoustic
