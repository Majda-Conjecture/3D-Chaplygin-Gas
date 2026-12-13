import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Integration by parts for two genuine time Sobolev graphs. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Interval RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem smooth_inner_derivative_integral {T : ℝ} (hT : 0 < T) (f g : smoothPaths E) :
    let a := (f : ℝ → E)
    let b := (g : ℝ → E)
    (∫ t, ⟪deriv a t, b t⟫ ∂timeMeasure T) + (∫ t, ⟪a t, deriv b t⟫ ∂timeMeasure T) =
      ⟪a T, b T⟫ - ⟪a 0, b 0⟫ := by
  intro a b
  have ha : Continuous a := (smoothPaths_contDiff f).continuous
  have hb : Continuous b := (smoothPaths_contDiff g).continuous
  have hda : Continuous (deriv a) := (smoothPaths_contDiff_one f).continuous_deriv_one
  have hdb : Continuous (deriv b) := (smoothPaths_contDiff_one g).continuous_deriv_one
  have hF : Continuous (fun t => ⟪deriv a t, b t⟫) := hda.inner hb
  have hG : Continuous (fun t => ⟪a t, deriv b t⟫) := ha.inner hdb
  have hFI : IntervalIntegrable (fun t => ⟪deriv a t, b t⟫) volume 0 T := hF.intervalIntegrable 0 T
  have hGI : IntervalIntegrable (fun t => ⟪a t, deriv b t⟫) volume 0 T := hG.intervalIntegrable 0 T
  have hs (t : ℝ) : HasDerivAt (fun s => ⟪a s, b s⟫)
      (⟪deriv a t, b t⟫ + ⟪a t, deriv b t⟫) t := by
    rw [add_comm]
    exact HasDerivAt.inner ℝ ((smoothPaths_differentiable f t).hasDerivAt)
      ((smoothPaths_differentiable g t).hasDerivAt)
  change (∫ t in Ioc 0 T, ⟪deriv a t, b t⟫) + (∫ t in Ioc 0 T, ⟪a t, deriv b t⟫) = _
  rw [← intervalIntegral.integral_of_le hT.le, ← intervalIntegral.integral_of_le hT.le,
    ← intervalIntegral.integral_add hFI hGI]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hs t) (hFI.add hGI)

set_option maxHeartbeats 900000 in
/-- The two trace terms give the boundary contribution for the integration by
parts of the genuine Bochner inner product. -/
theorem H1_inner_time_parts {T : ℝ} (hT : 0 < T) (u w : H1 (E := E) T) :
    ⟪(u : Graph T E).snd, (w : Graph T E).fst⟫ + ⟪(u : Graph T E).fst, (w : Graph T E).snd⟫ =
      ⟪trace hT u (rightEndpoint hT.le), trace hT w (rightEndpoint hT.le)⟫ -
        ⟪trace hT u (leftEndpoint hT.le), trace hT w (leftEndpoint hT.le)⟫ := by
  let V := H1 (E := E) T
  let f (u : V) := (u : Graph T E).fst
  let d (u : V) := (u : Graph T E).snd
  let eval (t : Icc (0 : ℝ) T) (u : V) := trace hT u t
  let l (p : V × V) := ⟪d p.1, f p.2⟫ + ⟪f p.1, d p.2⟫
  let r (p : V × V) :=
    ⟪eval (rightEndpoint hT.le) p.1, eval (rightEndpoint hT.le) p.2⟫ -
      ⟪eval (leftEndpoint hT.le) p.1, eval (leftEndpoint hT.le) p.2⟫
  have hf : Continuous f := (WithLp.continuous_fst 2 (TimeL2 T E) (TimeL2 T E)).comp continuous_subtype_val
  have hd : Continuous d := (WithLp.continuous_snd 2 (TimeL2 T E) (TimeL2 T E)).comp continuous_subtype_val
  have hEval (t : Icc (0 : ℝ) T) : Continuous (eval t) :=
    (ContinuousMap.evalCLM ℝ t).continuous.comp (trace hT).continuous
  have hl : Continuous l :=
    ((hd.comp continuous_fst).inner (hf.comp continuous_snd)).add
      ((hf.comp continuous_fst).inner (hd.comp continuous_snd))
  have hr : Continuous r :=
    (((hEval _).comp continuous_fst).inner ((hEval _).comp continuous_snd)).sub
      (((hEval _).comp continuous_fst).inner ((hEval _).comp continuous_snd))
  let X := smoothInH1 (E := E) T
  have hDense := (denseRange_smoothInH1 (E := E) T).prodMap (denseRange_smoothInH1 (E := E) T)
  change l (u, w) = r (u, w)
  refine hDense.induction_on (u, w) (isClosed_eq hl hr) ?_
  rintro ⟨a, b⟩
  change l (X a, X b) = r (X a, X b)
  have h₁ : ⟪d (X a), f (X b)⟫ = ∫ t, ⟪deriv (a : ℝ → E) t, (b : ℝ → E) t⟫ ∂timeMeasure T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [smoothGraph_snd_ae T a, smoothGraph_fst_ae T b] with t ha hb
    exact congrArg₂ (fun p q : E => ⟪p, q⟫) ha hb
  have h₂ : ⟪f (X a), d (X b)⟫ = ∫ t, ⟪(a : ℝ → E) t, deriv (b : ℝ → E) t⟫ ∂timeMeasure T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [smoothGraph_fst_ae T a, smoothGraph_snd_ae T b] with t ha hb
    exact congrArg₂ (fun p q : E => ⟪p, q⟫) ha hb
  simp only [l, r, h₁, h₂, eval, X, trace_smooth, smoothTrace_apply]
  exact smooth_inner_derivative_integral hT a b

end ChaplyginBlowup.TimeSobolev
