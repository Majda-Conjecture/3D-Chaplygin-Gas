import ChaplyginBlowup.ClosedSlabFlowEvolution

/-! The zeroth and first spatial derivatives in the closed-slab flow
give the actual position and Jacobian as continuously differentiable maps. -/

noncomputable section

open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem closedFlow_contDiffOn_of_first_spatialJets {W : SpaceTime → Space} {S : Set SpaceTime}
    (h₀ : ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ 0 (fun x => W (z.1,x)) z.2) S)
    (h₁ : ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ 1 (fun x => W (z.1,x)) z.2) S) :
    ContDiffOn ℝ 1 W S ∧ ContDiffOn ℝ 1 (velocityJacobian W) S := by
  let L₀ := (continuousMultilinearCurryFin0 ℝ Space Space).toContinuousLinearEquiv.toContinuousLinearMap
  let L₁ := (continuousMultilinearCurryFin1 ℝ Space Space).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨(L₀.contDiff.comp_contDiffOn h₀).congr ?_,(L₁.contDiff.comp_contDiffOn h₁).congr ?_⟩
  · intro z _
    change W z = continuousMultilinearCurryFin0 ℝ Space Space (iteratedFDeriv ℝ 0 (fun x => W (z.1,x)) z.2)
    rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  · intro z _
    change velocityJacobian W z = continuousMultilinearCurryFin1 ℝ Space Space (iteratedFDeriv ℝ 1 (fun x => W (z.1,x)) z.2)
    ext x
    rw [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply] <;> rfl

end ChaplyginBlowup.Acoustic
