import ChaplyginBlowup.AcousticCurlFlowUniqueness
import ChaplyginBlowup.SmoothParticleFlowJets
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The curl pullback uses the first time derivative of the particle path
and of its actual first spatial derivative. Both are read from the
continuous time path equation. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 7500000 in
theorem flowJacobian_timeRate_of_particlePaths {T : ℝ} (hT : 0 < T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space)
    {X v : SpaceTime → Space} {P : Space → Trace T Space} (hP : ContDiff ℝ ∞ P)
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hAV : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (A.superposition (P x))) (a : Space) :
    ContinuousOn (fun t => X (t,a)) (Icc 0 T) ∧
    ContinuousOn (fun t => velocityJacobian X (t,a)) (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => X (s,a)) (v (t,X (t,a))) (Icc 0 T) t) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => velocityJacobian X (s,a))
      (velocityJacobian v (t,X (t,a))*velocityJacobian X (t,a)) (Icc 0 T) t := by
  let I := Icc (0:ℝ) T
  let W (t : ℝ) (x : Space) := traceExtension hT.le (P x) t
  let B (t : ℝ) (x : Space) := A.field (projIcc 0 T hT.le t) x
  have hW (t : ℝ) (ht : t ∈ I) : W t = fun x => X (t,x) := by
    funext x
    simpa only [W,traceExtension,projIcc_of_mem hT.le ht] using hPX x ⟨t,ht⟩
  have hB (t : ℝ) (ht : t ∈ I) : B t = fun x => v (t,x) := by
    funext x
    simpa only [B,projIcc_of_mem hT.le ht] using hAV ⟨t,ht⟩ x
  let L₀ := (continuousMultilinearCurryFin0 ℝ Space Space).toContinuousLinearEquiv.toContinuousLinearMap
  let L₁ := (continuousMultilinearCurryFin1 ℝ Space Space).toContinuousLinearEquiv.toContinuousLinearMap
  have hL₀ (f : Space → Space) (x : Space) : L₀ (iteratedFDeriv ℝ 0 f x) = f x :=
    (continuousMultilinearCurryFin0 ℝ Space Space).apply_symm_apply _
  have hL₁ (f : Space → Space) (x : Space) : L₁ (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
    apply ContinuousLinearMap.ext
    intro e
    change continuousMultilinearCurryFin1 ℝ Space Space (iteratedFDeriv ℝ 1 f x) e = _
    rw [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply] <;> rfl
  have hJet := particleFlowSpatialJets_hasDerivWithinAt hT.le A hP hEq
  have hCont₁ : Continuous (fun s => fderiv ℝ (W s) a) := by
    have hj : Continuous (fun s : ℝ => iteratedFDeriv ℝ 1 (W s) a) :=
      (hJet 1).1.comp (continuous_id.prodMk continuous_const)
    exact (L₁.continuous.comp hj).congr (fun s => hL₁ (W s) a)
  refine ⟨(show Continuous (fun s => W s a) from (P a).continuous.comp continuous_projIcc).continuousOn.congr
      (fun s hs => (congrFun (hW s hs) a).symm),
    hCont₁.continuousOn.congr (fun s hs => by
      change fderiv ℝ (fun y => X (s,y)) a = fderiv ℝ (W s) a
      rw [hW s hs]), ?_, ?_⟩
  · intro t hti
    have h := L₀.hasFDerivAt.comp_hasDerivWithinAt t ((hJet 0).2.2 t hti a)
    change HasDerivWithinAt (fun s => L₀ (iteratedFDeriv ℝ 0 (W s) a))
      (L₀ (iteratedFDeriv ℝ 0 (B t ∘ W t) a)) I t at h
    simp only [hL₀,Function.comp_apply,hB t hti,hW t hti] at h
    exact (h.congr_of_mem (fun s hs => (congrFun (hW s hs) a).symm) hti)
  · intro t hti
    have hVx : Differentiable ℝ (B t) := (A.smooth (projIcc 0 T hT.le t)).differentiable (by simp)
    let E : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le t)
    have hWx : Differentiable ℝ (W t) := by
      change Differentiable ℝ (E ∘ P)
      exact (E.contDiff.comp hP).differentiable (by simp)
    have h := L₁.hasFDerivAt.comp_hasDerivWithinAt t ((hJet 1).2.2 t hti a)
    change HasDerivWithinAt (fun s => L₁ (iteratedFDeriv ℝ 1 (W s) a))
      (L₁ (iteratedFDeriv ℝ 1 (B t ∘ W t) a)) I t at h
    simp only [hL₁] at h
    rw [fderiv_comp a (hVx (W t a)) (hWx a),hB t hti,hW t hti] at h
    exact h.congr_of_mem (fun s hs => by
      change fderiv ℝ (fun y => X (s,y)) a = fderiv ℝ (W s) a
      rw [hW s hs]) hti

set_option maxHeartbeats 5500000 in
theorem acousticCurl_eq_zero_of_materialEquation_of_particlePaths {T : ℝ} (hT : 0 < T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space)
    {X v : SpaceTime → Space} {P : Space → Trace T Space} (hP : ContDiff ℝ ∞ P)
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hAV : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (A.superposition (P x)))
    (hInv : ∀ t ∈ Icc 0 T, ∀ a, IsUnit (velocityJacobian X (t,a)))
    (hSurj : ∀ t ∈ Icc 0 T, Function.Surjective (fun a => X (t,a)))
    (C : SpaceTime → Space →L[ℝ] Space)
    (hContinuous : ContinuousOn C (Icc 0 T ×ˢ (univ : Set Space)))
    (hDifferentiable : ∀ y : SpaceTime, y.1 ∈ Ioo 0 T → DifferentiableAt ℝ C y)
    (hEquation : ∀ y : SpaceTime, y.1 ∈ Ioo 0 T →
      materialDerivative v C y = -((velocityJacobian v y).adjoint*C y+C y*velocityJacobian v y))
    (hInitial : ∀ x, C (0,x) = 0) :
    ∀ t ∈ Icc 0 T, ∀ x, C (t,x) = 0 := by
  intro t ht x
  obtain ⟨a,ha⟩ := hSurj t ht x
  let F (s : ℝ) := velocityJacobian X (s,a)
  let Q (s : ℝ) := C (s,X (s,a))
  let M (s : ℝ) := velocityJacobian v (s,X (s,a))
  obtain ⟨hX,hFc,hXder,hFder⟩ := flowJacobian_timeRate_of_particlePaths hT A hP hPX hAV hEq a
  have hLift : ContinuousOn (fun s => (s,X (s,a))) (Icc 0 T) := continuous_id.continuousOn.prodMk hX
  have hQc : ContinuousOn Q (Icc 0 T) := hContinuous.comp hLift
    (fun s hs => ⟨hs,mem_univ (X (s,a))⟩)
  have hQder (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) : HasDerivAt Q (-((M s).adjoint*Q s+Q s*M s)) s := by
    have hd := (hDifferentiable (s,X (s,a)) hs).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk ((hXder s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)))
    change HasDerivAt Q (materialDerivative v C (s,X (s,a))) s at hd
    exact hEquation (s,X (s,a)) hs ▸ hd
  have hFi (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt F (M s*F s) s :=
    (hFder s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hQ := acousticCurl_along_flow_eq_zero hT F Q M hFc hQc hFi hQder
    (fun s hs => hInv s hs a) (hInitial (X (0,a))) t ht
  change C (t,X (t,a)) = 0 at hQ
  simpa only [ha] using hQ

end ChaplyginBlowup.Acoustic
