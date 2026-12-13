import ChaplyginBlowup.ClosedSlabSpatialPath
import ChaplyginBlowup.TimeGraphCoefficientTrace

/-! First time derivatives of bounded continuous spatial coefficients
act on the same complex (H¹) graph, with its true endpoint values. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.TimeSobolev
open ChaplyginBlowup.Acoustic

local notation "L²c" => HilbertSpatialL2 ℂ

def boundedComplexSpatialMultiplier :
    (Space →ᵇ (ℂ →L[ℝ] ℂ)) →L[ℝ] (HilbertSpatialL2 ℂ →L[ℝ] HilbertSpatialL2 ℂ) := by
  let A : (Space →ᵇ (ℂ →L[ℝ] ℂ)) →ₗ[ℝ] Lp (ℂ →L[ℝ] ℂ) ∞ (volume : Measure Space) :=
    { toFun := fun f => (f.memLp_top (μ := (volume : Measure Space))).toLp (f : Space → ℂ →L[ℝ] ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let B := A.mkContinuous 1 (fun (f : Space →ᵇ (ℂ →L[ℝ] ℂ)) => by
    rw [one_mul]
    change ‖(f.memLp_top (μ := (volume : Measure Space))).toLp (f : Space → ℂ →L[ℝ] ℂ)‖ ≤ ‖f‖
    rw [Lp.norm_toLp,eLpNorm_exponent_top]
    calc
      _ ≤ (ENNReal.ofReal ‖f‖).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall f.norm_coe_le_norm))
      _ = ‖f‖ := ENNReal.toReal_ofReal (norm_nonneg f))
  exact (operatorFieldOnL2 (volume : Measure Space)).comp B

theorem boundedComplexSpatialMultiplier_ae (f : Space →ᵇ (ℂ →L[ℝ] ℂ)) (u : HilbertSpatialL2 ℂ) :
    ∀ᵐ x ∂(volume : Measure Space), boundedComplexSpatialMultiplier f u x = f x (u x) := by
  let hf := f.memLp_top (μ := (volume : Measure Space))
  filter_upwards [operatorFieldOnL2_ae (volume : Measure Space) (hf.toLp _) u,hf.coeFn_toLp] with x hx hy
  exact hx.trans (congrArg (fun M : ℂ →L[ℝ] ℂ => M (u x)) hy)

set_option maxHeartbeats 3400000 in
private theorem exists_complex_timeOperatorProduct_trace_derivative {T : ℝ} (hT : 0 < T)
    (P Q : ℝ → L²c →L[ℝ] L²c) (hP : ContinuousOn P (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T))
    (hPQ : ∀ t ∈ Ioo 0 T, HasDerivAt P (Q t) t) (u : H1 (E := L²c) T) :
    ∃ w : H1 (E := L²c) T,
      (∀ᵐ t ∂timeMeasure T, (w : Graph T L²c).fst t = P t ((u : Graph T L²c).fst t)) ∧
      (∀ᵐ t ∂timeMeasure T, (w : Graph T L²c).snd t =
        Q t ((u : Graph T L²c).fst t)+P t ((u : Graph T L²c).snd t)) ∧
      ∀ t : Icc 0 T, trace hT w t = P t (trace hT u t) := by
  have hOp := exists_timeOperator_action (T := T) P hP
  rcases hOp with ⟨M,hM⟩
  have hDerOp := exists_timeOperator_action (T := T) Q hQ
  rcases hDerOp with ⟨N,hN⟩
  let U : Graph T L²c := u
  let W : Graph T L²c := timeOperatorProductGraph M N U
  have hW : W ∈ H1 (E := L²c) T :=
    timeOperatorProductGraph_mem_H1 hT P Q hP hQ hPQ M N hM hN u.property
  let w : H1 (E := L²c) T := ⟨W,hW⟩
  have hVal : ∀ᵐ t ∂timeMeasure T, (w : Graph T L²c).fst t = P t (U.fst t) := by
    change (W.fst : ℝ → L²c) =ᵐ[timeMeasure T] fun t => P t (U.fst t)
    rw [show W.fst = M U.fst from timeOperatorProductGraph_fst M N U]
    exact hM U.fst
  refine ⟨w,hVal,?_,trace_eq_timeOperator_apply hT P hP u w hVal⟩
  change ∀ᵐ t ∂timeMeasure T, W.snd t = Q t (U.fst t)+P t (U.snd t)
  rw [show W.snd = N U.fst+M U.snd from timeOperatorProductGraph_snd M N U]
  filter_upwards [Lp.coeFn_add (N U.fst) (M U.snd),hN U.fst,hM U.snd] with t hAdd hn hm
  exact hAdd.trans (congrArg₂ (·+·) hn hm)

set_option maxHeartbeats 7600000 in
theorem exists_timeSpatialCoefficient_graph_of_closedPaths {T : ℝ} (hT : 0 < T)
    (A B : SpaceTime → ℂ →L[ℝ] ℂ)
    (F D : Icc (0:ℝ) T → Space →ᵇ (ℂ →L[ℝ] ℂ)) (hF : Continuous F) (hD : Continuous D)
    (hRep : ∀ t x, F t x = A (t,x)) (hDerivative : ∀ t x, D t x = B (t,x))
    (hRate : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt
      (fun s => A (s,x)) (B (t,x)) (Icc 0 T) (t:ℝ))
    (u : H1 (E := L²c) T) :
    ∃ w : H1 (E := L²c) T,
      (∀ᵐ t ∂timeMeasure T, (fun a => (w : Graph T L²c).fst t a) =ᵐ[volume]
        fun a => A (t,a) ((u : Graph T L²c).fst t a)) ∧
      (∀ᵐ t ∂timeMeasure T, (fun a => (w : Graph T L²c).snd t a) =ᵐ[volume]
        fun a => B (t,a) ((u : Graph T L²c).fst t a)+A (t,a) ((u : Graph T L²c).snd t a)) ∧
      ∀ t : Icc 0 T, (trace hT w t : Space → ℂ) =ᵐ[volume] fun a => A (t,a) (trace hT u t a) := by
  let I := Icc (0:ℝ) T
  let P (t : ℝ) := boundedComplexSpatialMultiplier (F (projIcc 0 T hT.le t))
  let Q (t : ℝ) := boundedComplexSpatialMultiplier (D (projIcc 0 T hT.le t))
  have hP : Continuous P := boundedComplexSpatialMultiplier.continuous.comp (hF.comp continuous_projIcc)
  have hQ : Continuous Q := boundedComplexSpatialMultiplier.continuous.comp (hD.comp continuous_projIcc)
  have hPQ (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt P (Q t) t := by
    have h := hasDerivAt_boundedSpatialPath_of_within hT.le A F D hF hD hRep
      (fun s x => (hDerivative s x).symm ▸ hRate s x) ht
    change HasDerivAt (boundedComplexSpatialMultiplier ∘ (fun s => F (projIcc 0 T hT.le s)))
      (boundedComplexSpatialMultiplier (D (projIcc 0 T hT.le t))) t
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)]
    exact boundedComplexSpatialMultiplier.hasFDerivAt.comp_hasDerivAt t h
  have hAe (t : ℝ) (ht : t ∈ I) (f : L²c) :
      (∀ᵐ x ∂volume, P t f x = A (t,x) (f x)) ∧ (∀ᵐ x ∂volume, Q t f x = B (t,x) (f x)) := by
    constructor
    · simpa only [P,projIcc_of_mem hT.le ht,hRep] using
        boundedComplexSpatialMultiplier_ae (F ⟨t,ht⟩) f
    · simpa only [Q,projIcc_of_mem hT.le ht,hDerivative] using
        boundedComplexSpatialMultiplier_ae (D ⟨t,ht⟩) f
  obtain ⟨w,hVal,hDer,hTrace⟩ :=
    exists_complex_timeOperatorProduct_trace_derivative hT P Q hP.continuousOn hQ.continuousOn hPQ u
  let U : Graph T L²c := u
  let W : Graph T L²c := w
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ I := (ae_timeInterior T).mono fun _ ht => Ioo_subset_Icc_self ht
  refine ⟨w,?_,?_,?_⟩
  · filter_upwards [hTime,hVal] with t ht he
    change (W.fst t : Space → ℂ) =ᵐ[volume] fun x => A (t,x) (U.fst t x)
    rw [show W.fst t = P t (U.fst t) from he]
    exact (hAe t ht (U.fst t)).1
  · filter_upwards [hTime,hDer] with t ht he
    change (W.snd t : Space → ℂ) =ᵐ[volume] fun a => B (t,a) (U.fst t a)+A (t,a) (U.snd t a)
    rw [show W.snd t = Q t (U.fst t)+P t (U.snd t) from he]
    filter_upwards [Lp.coeFn_add (Q t (U.fst t)) (P t (U.snd t)),
      (hAe t ht (U.fst t)).2,(hAe t ht (U.snd t)).1] with x hAdd hV hD
    exact hAdd.trans (congrArg₂ (·+·) hV hD)
  · intro t
    rw [hTrace t]
    exact (hAe t t.property (trace hT u t)).1

end ChaplyginBlowup.TimeSobolev
