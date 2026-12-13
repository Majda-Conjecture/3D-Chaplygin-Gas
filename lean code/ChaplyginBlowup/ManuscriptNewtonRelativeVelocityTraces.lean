import ChaplyginBlowup.ManuscriptNewtonRelativeFlow
import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.ClosedSpatialJetComposition
import ChaplyginBlowup.SpatialCoefficientTraceComposition
import ChaplyginBlowup.SpatialCoefficientTraceRingInverse

/-! The relative velocity inherits its closed traces from the same
prepared displacement and the physical velocity correction. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 17000000 in
theorem newtonRelativeVelocity_closedSpatialTraces {T K : ℝ} (hK : 0 ≤ K)
    {X v w : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2) S) →
    ContDiffOn ℝ 1 w S →
    (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => w (t,x))) →
    (∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => X (t,x)-x)) →
    (∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => w (t,x))) →
    (∀ (t : I) x, ‖inverseFlowJacobian X (t,x)‖ ≤ K) →
    let b := newtonRelativeVelocity X w
    ContDiffOn ℝ 1 b S ∧
      (∀ t : I, ContDiff ℝ ∞ (fun x => b (t,x))) ∧
      ∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => b (t,x)) := by
  intro I S hXJet hwJoint hX hw hDis hW hInv b
  let J := velocityJacobian X
  let G := inverseFlowJacobian X
  let U (z : SpaceTime) := w (z.1,X z)
  have hXs : ContDiffOn ℝ 1 X S := contDiffOn_one_of_spatialJet_zero (hXJet 0)
  have hJs : ContDiffOn ℝ 1 J S :=
    contDiffOn_one_of_spatialJet_zero (velocityJacobian_spatialJet_contDiffOn_one hXJet 0)
  have hGs : ContDiffOn ℝ 1 G S := by
    intro z hz
    obtain ⟨u,hu⟩ := hFlow.jacobian_isUnit ⟨z.1,hz.1⟩ z.2
    have hi := contDiffAt_ringInverse ℝ (n := 1) u
    rw [hu] at hi
    exact hi.comp_contDiffWithinAt z (hJs z hz)
  have hUs : ContDiffOn ℝ 1 U S :=
    hwJoint.comp (contDiffOn_fst.prodMk hXs) (fun z hz => ⟨hz.1,mem_univ (X z)⟩)
  have hGSmooth (t : I) : ContDiff ℝ ∞ (fun x => G (t,x)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨u,hu⟩ := hFlow.jacobian_isUnit t x
    have hi := contDiffAt_ringInverse ℝ (n := ∞) u
    rw [hu] at hi
    exact hi.comp x ((hX t).fderiv_right (by simp)).contDiffAt
  have hUSmooth (t : I) : ContDiff ℝ ∞ (fun x => U (t,x)) := (hw t).comp (hX t)
  refine ⟨hGs.clm_apply hUs,fun t => (hGSmooth t).clm_apply (hUSmooth t),?_⟩
  intro n
  have hJ : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => J (t,x)) :=
    HasContinuousBoundedSpatialDerivativesTo.fderiv_of_displacement hX (hDis (n+1))
  have hG : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => G (t,x)) :=
    HasContinuousBoundedSpatialDerivativesTo.ringInverse n (fun t => (hX t).fderiv_right (by simp))
      hFlow.jacobian_isUnit hK hInv hJ
  have hU : HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => U (t,x)) :=
    HasContinuousBoundedSpatialDerivativesTo.comp_of_displacement n hX (hDis n) _ hw (hW (n+1))
  exact hG.clm_apply hU hGSmooth hUSmooth

end ChaplyginBlowup.Acoustic
