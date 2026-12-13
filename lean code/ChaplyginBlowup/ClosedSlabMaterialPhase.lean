import ChaplyginBlowup.ClosedSlabSpatialJacobianTime
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema
import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.RayFromParticleFlow

/-! Pull a fixed label phase back by a smooth closed particle flow and
read its spatial and material derivatives on both time faces. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 15000000 in
theorem ClosedSlabFlowRegularity.material_phase_on_closed_slab
    {T : ℝ} {v : SpaceTime → Space} (Φ : ℝ → Space ≃ₜ Space) (hT : 0 < T)
    (regular : ClosedSlabFlowRegularity T (fun z => Φ z.1 z.2) v)
    (smoothX : ContDiffOn ℝ ∞ (fun z : SpaceTime => Φ z.1 z.2) (Icc 0 T ×ˢ (univ : Set Space)))
    (smoothY : ContDiffOn ℝ ∞ (fun z : SpaceTime => (Φ z.1).symm z.2) (Icc 0 T ×ˢ (univ : Set Space)))
    (m₀ : Space) :
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let l := innerSL ℝ m₀
    let φ (z : SpaceTime) := l (Y z)
    let m (z : SpaceTime) := (velocityJacobian Y z).adjoint m₀
    ContDiffOn ℝ ∞ φ slab ∧ ContDiffOn ℝ ∞ m slab ∧
    (∀ (t : I) y, φ (t,X (t,y)) = l y) ∧
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) (innerSL ℝ (m (t,x))) x) ∧
    (∀ (t : I) y, m (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) ∧
    EqOn (fun z => fderivWithin ℝ φ slab z (1,v z)) 0 slab ∧
    (m₀ ≠ 0 → ∀ z ∈ slab, m z ≠ 0) := by
  intro I slab X Y l φ m
  have hφ : ContDiffOn ℝ ∞ φ slab := l.contDiff.comp_contDiffOn smoothY
  have hJ : ContDiffOn ℝ ∞ (velocityJacobian Y) slab :=
    (closedSlab_spatialJacobian_time_derivative hT smoothY).1
  let ad := (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv
  have hm : ContDiffOn ℝ ∞ m slab :=
    (ad.contDiff.comp_contDiffOn hJ).clm_apply contDiffOn_const
  have hYX (t : ℝ) (y : Space) : Y (t,X (t,y)) = y := (Φ t).symm_apply_apply y
  have hXY (t : ℝ) (x : Space) : X (t,Y (t,x)) = x := (Φ t).apply_symm_apply x
  have hPhase (t : I) y : φ (t,X (t,y)) = l y := congrArg l (hYX t y)
  have hXs (t : I) : Differentiable ℝ (Φ t : Space → Space) :=
    (contDiffOn_univ.mp (smoothX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))).differentiable (by simp : (∞:ℕ∞ω) ≠ 0)
  have hYs (t : I) : Differentiable ℝ ((Φ t).symm : Space → Space) :=
    (contDiffOn_univ.mp (smoothY.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))).differentiable (by simp : (∞:ℕ∞ω) ≠ 0)
  have hRead (t : I) (y : Space) : m (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y) := by
    have h := inverseFlowJacobian_eq_fderiv_symm Φ t y (hXs t) (hYs t)
    exact congrArg (fun A : Space →L[ℝ] Space => A.adjoint m₀) h.symm
  refine ⟨hφ,hm,hPhase,?_,hRead,?_,?_⟩
  · intro t x
    have hD := l.hasFDerivAt.comp x ((hYs t) x).hasFDerivAt
    have he : l.comp (velocityJacobian Y (t,x)) = innerSL ℝ (m (t,x)) := by
      ext a
      exact (adjoint_inner_left (velocityJacobian Y (t,x)) a m₀).symm
    change HasFDerivAt (fun y => φ (t,y)) (l.comp (velocityJacobian Y (t,x))) x at hD
    rwa [he] at hD
  · rintro ⟨t,x⟩ ht
    let a : I := ⟨t,ht.1⟩
    let y := Y (t,x)
    let path (s : ℝ) : SpaceTime := (s,X (s,y))
    have hp : HasDerivWithinAt path (1,v (t,X (t,y))) I t :=
      (hasDerivWithinAt_id t I).prodMk (regular.path_rate a y)
    have hMap : MapsTo path I slab := fun _ h => ⟨h,mem_univ _⟩
    have hPhiD := (hφ.differentiableOn (by simp) (path t) (hMap a.property)).hasFDerivWithinAt
    have hDer := hPhiD.comp_hasDerivWithinAt t hp hMap
    have hEq : EqOn (φ ∘ path) (fun _ => l y) I :=
      fun s hs => hPhase ⟨s,hs⟩ y
    have hConst : HasDerivWithinAt (fun _ => l y)
        (fderivWithin ℝ φ slab (t,X (t,y)) (1,v (t,X (t,y)))) I t :=
      hDer.congr_of_mem hEq.symm a.property
    have hz := (hConst.derivWithin (uniqueDiffOn_Icc hT t a.property)).symm.trans
      (show derivWithin (fun _ : ℝ => l y) I t = 0 by simp)
    rw [show X (t,y) = x from hXY t x] at hz
    exact hz
  · intro h₀
    rintro ⟨t,x⟩ ht hz
    let a : I := ⟨t,ht.1⟩
    let y := Y (t,x)
    have h := hRead a y
    rw [show X (t,y) = x from hXY t x,hz] at h
    have hPull := transportedPhaseCovector_pullback (regular.jacobian_isUnit a y) m₀
    rw [← h,map_zero] at hPull
    exact h₀ hPull.symm

end ChaplyginBlowup.Acoustic
