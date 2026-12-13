import ChaplyginBlowup.SmoothParticleFlowJets
import ChaplyginBlowup.SlabVariationalEquiv

/-! The actual spatial Jacobian evolves by the velocity gradient and
is invertible even at the two ends of the closed time slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup

open TimeSobolev EulerContinuousTimeIntegral EulerFinitePathTensor

set_option maxHeartbeats 7800000 in
/-- Recover the genuine two families of Jacobians as smooth functions
of the label with values in continuous time paths. -/
theorem exists_smoothParticle_jacobian_paths {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T : ℝ}
    (A : SmoothTimeField (Icc (0:ℝ) T) E E) {P : E → Trace T E}
    (hP : ContDiff ℝ ∞ P) :
    ∃ F M : E → Trace T (E →L[ℝ] E), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ M ∧
      ∀ a (t : Icc (0:ℝ) T),
        F a t = fderiv ℝ (fun x => P x t) a ∧
        M a t = fderiv ℝ (A.field t : E → E) (P a t) := by
  let I := Icc (0:ℝ) T
  let N := (continuousMultilinearCurryFin1 ℝ E (Trace T E)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := (continuousMultilinearCurryFin1 ℝ E E).toContinuousLinearEquiv.toContinuousLinearMap
  let J := (C.compLeftContinuous ℝ I).comp (tensorPathMap 1)
  let F := J ∘ iteratedFDeriv ℝ 1 P
  let M := A.derivative.superposition ∘ P
  have hN : iteratedFDeriv ℝ 1 P = N ∘ fderiv ℝ P := by
    funext a
    apply ContinuousMultilinearMap.ext
    intro w
    change iteratedFDeriv ℝ 1 P a w = (continuousMultilinearCurryFin1 ℝ E (Trace T E)).symm
      (fderiv ℝ P a) w
    rw [iteratedFDeriv_one_apply,continuousMultilinearCurryFin1_symm_apply]
  have hF : ContDiff ℝ ∞ F := by
    change ContDiff ℝ ∞ (J ∘ iteratedFDeriv ℝ 1 P)
    rw [hN]
    exact J.contDiff.comp (N.contDiff.comp
      (hP.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one] <;> exact le_rfl)))
  refine ⟨F,M,hF,A.derivative.superposition_contDiff.comp hP,fun a t => ⟨?_,?_⟩⟩
  · apply ContinuousLinearMap.ext
    intro e
    change continuousMultilinearCurryFin1 ℝ E E
      (tensorPathMap 1 (iteratedFDeriv ℝ 1 P a) t) e = _
    rw [tensorPath_iteratedFDeriv P hP,continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
    simp
  · exact A.derivativeField_eq t (P a t)

set_option maxHeartbeats 9400000 in
theorem smoothParticle_jacobian_evolution {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) E E) {P : E → Trace T E}
    (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x))) (a : E) :
    let X (t : ℝ) (x : E) := traceExtension hT (P x) t
    let v (t : ℝ) (x : E) := A.field (projIcc 0 T hT t) x
    let F (t : ℝ) := fderiv ℝ (X t) a
    let D (t : ℝ) := fderiv ℝ (v t) (X t a)
    F 0 = ContinuousLinearMap.id ℝ E ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt F ((D t).comp (F t)) (Icc 0 T) t) ∧
    ∀ t ∈ Icc 0 T, ∃ J : E ≃L[ℝ] E, (J : E →L[ℝ] E) = F t := by
  intro X v F D
  let M := (continuousMultilinearCurryFin1 ℝ E E).toContinuousLinearEquiv.toContinuousLinearMap
  have hFirst {f : E → E} {x : E} : M (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
    apply ContinuousLinearMap.ext
    intro e
    change continuousMultilinearCurryFin1 ℝ E E (iteratedFDeriv ℝ 1 f x) e = _
    rw [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
    simp
  have hC : Continuous D := by
    have he : D = fun t => A.derivativeField (projIcc 0 T hT t) (X t a) :=
      funext fun _ => (A.derivativeField_eq _ _).symm
    rw [he]
    have hX : Continuous (fun t => X t a) := (P a).continuous.comp continuous_projIcc
    exact continuous_eval.comp
      ((A.derivativeField.continuous.comp continuous_projIcc).prodMk hX)
  have hX₀ : X 0 = id := by
    funext x
    let s : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
    have hs : projIcc 0 T hT 0 = s := projIcc_of_mem hT s.property
    change P x (projIcc 0 T hT 0) = x
    rw [hs,hEq x]
    change x+integral T hT (A.superposition (P x)) s = x
    rw [show integral T hT (A.superposition (P x)) s = 0 from integral_initial T hT _,
      add_zero]
  have h₀ : F 0 = ContinuousLinearMap.id ℝ E := by simpa only [F,hX₀] using fderiv_id (𝕜 := ℝ) (x := a)
  have hDif (t : ℝ) : DifferentiableAt ℝ (X t) a := by
    let ev : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ (projIcc 0 T hT t)
    change DifferentiableAt ℝ (ev ∘ P) a
    exact ((ev.contDiff.comp hP).differentiable (by simp)) a
  have hV (t : ℝ) : DifferentiableAt ℝ (v t) (X t a) :=
    (A.smooth (projIcc 0 T hT t)).differentiable (by simp) _
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt F ((D t).comp (F t)) (Icc 0 T) t := by
    have hJet := (particleFlowSpatialJets_hasDerivWithinAt hT A hP hEq 1).2.2 t ht a
    have h := M.hasFDerivAt.comp_hasDerivWithinAt t hJet
    change HasDerivWithinAt (fun r => M (iteratedFDeriv ℝ 1 (X r) a))
      (M (iteratedFDeriv ℝ 1 (v t ∘ X t) a)) (Icc 0 T) t at h
    simp only [hFirst] at h
    rw [fderiv_comp a (hV t) (hDif t)] at h
    exact h
  exact ⟨h₀,hF,exists_slabVariationalEquiv hT hC.continuousOn h₀ hF⟩

end ChaplyginBlowup
