import ChaplyginBlowup.TimeTraceMultiplier
import ChaplyginBlowup.TimeProjectedMomentum
import ChaplyginBlowup.TransverseForcedHistoryNormalizedDerivative
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The actual Gram, skew and projected force inherit parameter
regularity from the frame, frame rate and physical source time traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 13000000 in
theorem transverseHistory_traceCoefficients
    {T : ℝ} (hT : 0 ≤ T) {O : Set D} {n : ℕ∞ω}
    (M : Trace T (E →L[ℝ] F) →L[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T F))
    (hM : ∀ (B : Trace T (E →L[ℝ] F)) (z : TimeL2 T E),
      (M B z : ℝ → F) =ᵐ[timeMeasure T] fun t => (traceExtension hT B t) (z t))
    (Q Q₁ : D → Trace T (E →L[ℝ] F)) (f : D → Trace T F)
    (hQ : ContDiffOn ℝ n Q O) (hQ₁ : ContDiffOn ℝ n Q₁ O) (hf : ContDiffOn ℝ n f O) :
    let U : D → TimeL2 T E →L[ℝ] TimeL2 T F := M ∘ Q
    let U₁ : D → TimeL2 T E →L[ℝ] TimeL2 T F := M ∘ Q₁
    let G (x : D) := (U x).adjoint.comp (U x)
    let J (x : D) := (U x).adjoint.comp (U₁ x)-(U₁ x).adjoint.comp (U x)
    let g (x : D) := (U x).adjoint (traceToLp hT (f x))
    ContDiffOn ℝ n G O ∧ ContDiffOn ℝ n J O ∧ ContDiffOn ℝ n g O ∧
      ∀ x : D,
        (∀ z : TimeL2 T E, (G x z : ℝ → E) =ᵐ[timeMeasure T]
          fun t => gramOperator (traceExtension hT (Q x) t) (z t)) ∧
        (∀ z : TimeL2 T E, (J x z : ℝ → E) =ᵐ[timeMeasure T]
          fun t => -historySkew (traceExtension hT (Q x) t) (traceExtension hT (Q₁ x) t) (z t)) ∧
        ((g x : ℝ → E) =ᵐ[timeMeasure T]
          fun t => (traceExtension hT (Q x) t).adjoint (traceExtension hT (f x) t)) := by
  intro U U₁ G J g
  let adj : (TimeL2 T E →L[ℝ] TimeL2 T F) →L[ℝ] (TimeL2 T F →L[ℝ] TimeL2 T E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hMc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
    (E := Trace T (E →L[ℝ] F)) (F := TimeL2 T E →L[ℝ] TimeL2 T F) M
  have hU : ContDiffOn ℝ n U O :=
    ContDiff.comp_contDiffOn (f := Q) (g := fun B : Trace T (E →L[ℝ] F) => M B) hMc hQ
  have hU₁ : ContDiffOn ℝ n U₁ O :=
    ContDiff.comp_contDiffOn (f := Q₁) (g := fun B : Trace T (E →L[ℝ] F) => M B) hMc hQ₁
  have hac := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
    (E := TimeL2 T E →L[ℝ] TimeL2 T F) (F := TimeL2 T F →L[ℝ] TimeL2 T E) adj
  have hAdj : ContDiffOn ℝ n (fun x => (U x).adjoint) O :=
    ContDiff.comp_contDiffOn (f := U) (g := fun B : TimeL2 T E →L[ℝ] TimeL2 T F => adj B) hac hU
  have hAdj₁ : ContDiffOn ℝ n (fun x => (U₁ x).adjoint) O :=
    ContDiff.comp_contDiffOn (f := U₁) (g := fun B : TimeL2 T E →L[ℝ] TimeL2 T F => adj B) hac hU₁
  have hfC := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
    (E := Trace T F) (F := TimeL2 T F) (traceToLp hT)
  have hForce : ContDiffOn ℝ n (fun x => traceToLp hT (f x)) O :=
    ContDiff.comp_contDiffOn (f := f) (g := fun z : Trace T F => traceToLp hT z) hfC hf
  refine ⟨hAdj.clm_comp hU,(hAdj.clm_comp hU₁).sub (hAdj₁.clm_comp hU),hAdj.clm_apply hForce,?_⟩
  intro x
  let q := traceExtension hT (Q x)
  let q₁ := traceExtension hT (Q₁ x)
  have hqc : ContinuousOn q (Icc 0 T) :=
    ((Q x).continuous.comp continuous_projIcc).continuousOn
  have hqc₁ : ContinuousOn q₁ (Icc 0 T) :=
    ((Q₁ x).continuous.comp continuous_projIcc).continuousOn
  have hUAe (z : TimeL2 T E) : (U x z : ℝ → F) =ᵐ[timeMeasure T] fun t => q t (z t) :=
    hM (Q x) z
  have hU₁Ae (z : TimeL2 T E) : (U₁ x z : ℝ → F) =ᵐ[timeMeasure T] fun t => q₁ t (z t) :=
    hM (Q₁ x) z
  have hUadj := timeOperator_action_adjoint_ae q hqc (U x) hUAe
  have hUadj₁ := timeOperator_action_adjoint_ae q₁ hqc₁ (U₁ x) hU₁Ae
  refine ⟨?_,?_,?_⟩
  · intro z
    filter_upwards [hUadj (U x z),hUAe z] with t h₁ h₂
    change ((U x).adjoint (U x z)) t = (q t).adjoint (q t (z t))
    rw [h₁,h₂]
  · intro z
    filter_upwards [Lp.coeFn_sub ((U x).adjoint (U₁ x z)) ((U₁ x).adjoint (U x z)),
      hUadj (U₁ x z),hUadj₁ (U x z),hUAe z,hU₁Ae z] with t hSub h₁ h₂ h₃ h₄
    change ((U x).adjoint (U₁ x z)-(U₁ x).adjoint (U x z)) t = -historySkew (q t) (q₁ t) (z t)
    rw [hSub]
    change ((U x).adjoint (U₁ x z)) t-((U₁ x).adjoint (U x z)) t = _
    rw [h₁,h₂,h₃,h₄]
    simp only [historySkew,sub_apply,comp_apply]
    abel
  · filter_upwards [hUadj (traceToLp hT (f x)),traceToLp_ae hT (f x)] with t h₁ h₂
    change ((U x).adjoint (traceToLp hT (f x))) t = (q t).adjoint (traceExtension hT (f x) t)
    rw [h₁,h₂]

end ChaplyginBlowup.Ray
