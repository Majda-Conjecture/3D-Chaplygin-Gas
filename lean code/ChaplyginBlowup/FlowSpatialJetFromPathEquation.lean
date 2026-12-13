import ChaplyginBlowup.CompleteFlowSpatialBound

/-! The actual particle-flow variation from closed time paths. The
already verified tensor path equation is differentiated in the labels.
It only uses continuity in time of the spatial coefficient jets. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev EulerContinuousTimeIntegral EulerLinearDuhamel

set_option maxHeartbeats 17000000 in
theorem completeFlow_variationData_of_closedPath {T : ℝ} (hT : 0 ≤ T)
    {v X : SpaceTime → Space}
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x)))
    (s : Icc (0:ℝ) T) {V : Space → Space} (hV : ContDiff ℝ ∞ V)
    (hXV : ∀ x, X (s,V x) = x) (n : ℕ) (hn : 0 < n) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Y (z : SpaceTime) := X (z.1,V z.2)
    let J (z : SpaceTime) := iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2
    let H := flowVariationSource v Y n
    ContinuousOn H S ∧
      (∀ (t : I) x, HasDerivWithinAt (fun q => J (q,x))
        ((velocityJacobian v (flowLift X (t,V x))).compContinuousMultilinearMap (J (t,x))+
          H (t,x)) I t) ∧ (2 ≤ n → ∀ x, J (s,x) = 0) := by
  intro I S Y J H
  let Q := P ∘ V
  let b (t : ℝ) := A.field (projIcc 0 T hT t)
  let W (t : ℝ) (x : Space) := traceExtension hT (Q x) t
  let G (z : SpaceTime) := iteratedFDeriv ℝ n (b z.1 ∘ W z.1) z.2
  let J₀ (z : SpaceTime) := iteratedFDeriv ℝ n (W z.1) z.2
  have hQ : ContDiff ℝ ∞ Q := hP.comp hV
  have hQeq (x : Space) : Q x = (ContinuousLinearMap.const ℝ I) (V x) +
      integral T hT (A.superposition (Q x)) := hEq (V x)
  obtain ⟨hJ₀,hG,hDer⟩ := particlePathSpatialJets_hasDerivWithinAt hT A hQ hV hQeq n
  have hW (t : ℝ) (ht : t ∈ I) : W t = fun x => Y (t,x) := by
    funext x
    change P (V x) (projIcc 0 T hT t) = X (t,V x)
    simpa only [projIcc_of_mem hT ht] using hPX (V x) ⟨t,ht⟩
  have hb (t : ℝ) (ht : t ∈ I) : b t = fun y => v (t,y) := by
    funext x
    change A.field (projIcc 0 T hT t) x = v (t,x)
    rw [projIcc_of_mem hT ht]
    exact hAX ⟨t,ht⟩ x
  have hJ (z : SpaceTime) (hz : z ∈ S) : J z = J₀ z := by
    change iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2 =
      iteratedFDeriv ℝ n (W z.1) z.2
    rw [hW z.1 hz.1]
  let M (z : SpaceTime) := velocityJacobian v (flowLift X (z.1,V z.2))
  have hWc : Continuous (fun z : SpaceTime => W z.1 z.2) := by
    let C := continuousMultilinearCurryFin0 ℝ Space Space
    have hZ := (particlePathSpatialJets_hasDerivWithinAt hT A hQ hV hQeq 0).1
    exact (C.continuous.comp hZ).congr (fun z => by
      change C (iteratedFDeriv ℝ 0 (W z.1) z.2) = W z.1 z.2
      rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,C.apply_symm_apply])
  let F (z : SpaceTime) := A.derivative.field (projIcc 0 T hT z.1) (W z.1 z.2)
  have hF : Continuous F := by
    have hEval : Continuous (fun p : (Space →ᵇ (Space →L[ℝ] Space)) × Space => p.1 p.2) :=
      continuous_eval
    exact hEval.comp
      ((A.derivative.field.continuous.comp (continuous_projIcc.comp continuous_fst)).prodMk hWc)
  have hM : ContinuousOn M S := hF.continuousOn.congr (fun z hz => by
    have ht : z.1 ∈ I := hz.1
    let t : I := ⟨z.1,ht⟩
    let a := X (z.1,V z.2)
    dsimp only [F]
    rw [hW z.1 ht,projIcc_of_mem hT ht]
    change fderiv ℝ (fun y => v (z.1,y)) a = A.derivativeField t a
    have hRep : (A.field t : Space → Space) = fun y => v (z.1,y) := funext (hAX t)
    exact (congrArg (fun f : Space → Space => fderiv ℝ f a) hRep.symm).trans
      (A.derivativeField_eq t a).symm)
  have hGRep (z : SpaceTime) (hz : z ∈ S) :
      G z = (M z).compContinuousMultilinearMap (J z)+H z := by
    let t := z.1
    let x := z.2
    let eval : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ (projIcc 0 T hT t)
    have hWt : ContDiff ℝ ∞ (W t) := by
      change ContDiff ℝ ∞ (eval ∘ Q)
      exact eval.contDiff.comp hQ
    have hbt : ContDiff ℝ ∞ (b t) := A.smooth (projIcc 0 T hT t)
    change iteratedFDeriv ℝ n (b t ∘ W t) x = _
    rw [iteratedFDeriv_comp_eq_linear_add_rest hn
      ((contDiff_infty.mp hWt n).contDiffAt) ((contDiff_infty.mp hbt n).contDiffAt),
      hb t hz.1,hW t hz.1] <;> rfl
  have hJc : ContinuousOn J S := hJ₀.continuousOn.congr hJ
  have hMc : ContinuousOn (fun z => (M z).compContinuousMultilinearMap (J z)) S :=
    ((jetPostcomposition (E := Space) n).continuous.comp_continuousOn hM).clm_apply hJc
  refine ⟨(hG.continuousOn.sub hMc).congr (fun z hz => ?_),?_,?_⟩
  · change H z = G z-(M z).compContinuousMultilinearMap (J z)
    rw [hGRep z hz,add_sub_cancel_left]
  · intro t x
    have h := hDer t t.property x
    change HasDerivWithinAt (fun r => J₀ (r,x)) (G (t,x)) I t at h
    rw [hGRep (t,x) ⟨t.property,mem_univ _⟩] at h
    exact h.congr_of_mem (fun r hr => hJ (r,x) ⟨hr,mem_univ _⟩) t.property
  · intro hn₂ x
    rw [hJ (s,x) ⟨s.property,mem_univ _⟩]
    exact completeParticleFlow_highJet_initial hT s (fun y => (hPX (V y) s).trans (hXV y)) hn₂ x

end ChaplyginBlowup.Acoustic
