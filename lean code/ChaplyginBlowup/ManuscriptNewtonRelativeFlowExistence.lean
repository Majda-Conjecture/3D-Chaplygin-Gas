import ChaplyginBlowup.ClosedPhysicalParticleFlowPaths
import ChaplyginBlowup.ReanchoredFiniteParticleFlow
import ChaplyginBlowup.ManuscriptNewtonRelativeFlowClosedBounds

/-! Construct the relative flow of the actual Newton velocity
perturbation, then apply the prepared first-Jacobian bounds to the
composition. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 22000000 in
theorem exists_newtonRelativeFlow_with_composed_bounds
    {T K L : ℝ} (hT : 0 < T) (hL : 0 ≤ L) (hSmall : T*L ≤ 1)
    {X v w : SpaceTime → Space}
    (hX : ClosedSlabFlowRegularity T X v) (hX₀ : ∀ a, X (0,a) = a)
    (hV : ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)))
    (hDX : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ (fun y => X (t,y)) x)
    (hK : ∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K) :
    let b := newtonRelativeVelocity X w
    ContDiffOn ℝ 1 b (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => b (t,x))) →
    (∀ j, HasContinuousBoundedSpatialDerivativesTo j (fun (t : Icc (0:ℝ) T) x => b (t,x))) →
    (∀ t ∈ Icc 0 T, ∀ x, ‖velocityJacobian b (t,x)‖ ≤ L) →
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let Y (z : SpaceTime) := Φ z.1 z.2
      let V (z : SpaceTime) := (Φ z.1).symm z.2
      let Z (z : SpaceTime) := X (z.1,Y z)
      ClosedSlabFlowRegularity T Y b ∧ ContDiffOn ℝ 2 Y (Icc 0 T ×ˢ (univ : Set Space)) ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => Y (t,x)) ∧ ContDiff ℝ ∞ (fun x => V (t,x))) ∧
      (∀ a, Z (0,a) = a) ∧
      (∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => Z (s,a)) ((v+w) (t,Z (t,a)))
        (Icc 0 T) (t:ℝ)) ∧
      ∀ (t : Icc (0:ℝ) T) a, ‖velocityJacobian Z (t,a)‖ ≤ K*Real.exp 1 ∧
        ‖inverseFlowJacobian Z (t,a)‖ ≤ K*Real.exp 1 := by
  intro b hb hbs hWords hJac
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  obtain ⟨A,hA⟩ := exists_smoothTimeField_of_spatial_trace (fun (t : I) x => b (t,x)) hbs hWords
  let s₀ := leftEndpoint hT.le
  have hClamp : ContDiffOn ℝ 1 (fun z : SpaceTime => A.field (projIcc 0 T hT.le z.1) z.2) S := by
    apply hb.congr
    intro z hz
    simpa only [projIcc_of_mem hT.le hz.1] using hA ⟨z.1,hz.1⟩ z.2
  obtain ⟨Φ,_,_,hZero,hODE,hJoint,hYS,hVS⟩ := exists_contDiffTwo_particleFlow_with_anchor hT A s₀ hClamp
  let Y (z : SpaceTime) := Φ z.1 z.2
  let V (z : SpaceTime) := (Φ z.1).symm z.2
  have hY₀ (x : Space) : Y (0,x) = x := hZero x
  have hYODE (t : ℝ) (ht : t ∈ I) (x : Space) :
      HasDerivWithinAt (fun r => Y (r,x)) (b (t,Y (t,x))) I t := by
    simpa only [Y,projIcc_of_mem hT.le ht,hA ⟨t,ht⟩] using (hODE t x).hasDerivWithinAt (s := I)
  have hUnit (t : I) x : IsUnit (velocityJacobian Y (t,x)) := by
    let F := velocityJacobian Y (t,x)
    let G := velocityJacobian V (t,Y (t,x))
    have hf : HasFDerivAt (fun y => Y (t,y)) F x := ((hYS t).differentiable (by simp) x).hasFDerivAt
    have hg : HasFDerivAt (fun y => V (t,y)) G (Y (t,x)) :=
      ((hVS t).differentiable (by simp) (Y (t,x))).hasFDerivAt
    have hYX : V (t,Y (t,x)) = x := (Φ t).symm_apply_apply x
    have hf' : HasFDerivAt (fun y => Y (t,y)) F (V (t,Y (t,x))) := by
      simpa only [hYX] using hf
    have hfg := hf'.comp (Y (t,x)) hg
    have hgf := hg.comp x hf
    have hIdF : ((fun y => Y (t,y)) ∘ (fun y => V (t,y))) = _root_.id :=
      funext fun y => (Φ t).apply_symm_apply y
    have hIdG : ((fun y => V (t,y)) ∘ (fun y => Y (t,y))) = _root_.id :=
      funext fun y => (Φ t).symm_apply_apply y
    change HasFDerivAt ((fun y => Y (t,y)) ∘ (fun y => V (t,y))) (F.comp G) (Y (t,x)) at hfg
    change HasFDerivAt ((fun y => V (t,y)) ∘ (fun y => Y (t,y))) (G.comp F) x at hgf
    rw [hIdF] at hfg
    rw [hIdG] at hgf
    exact ⟨⟨F,G,hfg.unique (hasFDerivAt_id _),hgf.unique (hasFDerivAt_id _)⟩,rfl⟩
  obtain ⟨A',path,hPath,hA',hPX,hIntegral⟩ :=
    exists_particle_paths_of_closed_flow hT.le hL hYODE hY₀ hbs hWords
      (fun t => hJac t t.property)
  have hReg := closedSlabFlowRegularity_of_particlePaths hT A' hPath hPX hA' hIntegral hUnit
  have hFull := newtonRelativeFlow_comp_closed_bounds hL hSmall hX hReg hX₀ hY₀ hV hDX
    (fun t => (hYS t).differentiable (by simp)) hK hJac
  exact ⟨Φ,hReg,hJoint,fun t => ⟨hYS t,hVS t⟩,hFull⟩

end ChaplyginBlowup.Acoustic
