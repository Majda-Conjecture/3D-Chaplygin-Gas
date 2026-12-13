import ChaplyginBlowup.TimeWeakCauchyTrace
import ChaplyginBlowup.SpatialWeakDerivative

/-! Actual weak spatial derivatives of a Bochner time graph form the
same time graph at higher spatial order, with its continuous trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Distributions ENNReal

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 4300000 in
theorem weakSpatialDerivative_mem_H1 {T : ℝ} (hT : 0 < T) {e : Space}
    (u v du dv : TimeL2 T (HilbertSpatialL2 E))
    (hGraph : WithLp.toLp 2 (u,v) ∈ H1 (E := HilbertSpatialL2 E) T)
    (hu : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (u t) (du t))
    (hv : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (v t) (dv t)) :
    WithLp.toLp 2 (du,dv) ∈ H1 (E := HilbertSpatialL2 E) T := by
  apply mem_H1_of_weak_time_test hT du dv
  intro χ
  let τ := timeMeasure T
  let d := deriv (χ : ℝ → ℝ)
  have hdc : Continuous d :=
    (χ.contDiff.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).continuous_deriv_one
  have hd : ContinuousOn d (Icc 0 T) := hdc.continuousOn
  have hc : ContinuousOn (χ : ℝ → ℝ) (Icc 0 T) := χ.contDiff.continuous.continuousOn
  apply ext_inner_right ℝ
  intro y
  refine (denseRange_spatialTestL2 (K := E)).induction_on y
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro φ
  let p := spatialTestL2 φ
  let dp := spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)
  have hPair (f df : TimeL2 T (HilbertSpatialL2 E)) {a : ℝ → ℝ}
      (h : ∀ᵐ t ∂τ, IsSpatialWeakDerivative e (f t) (df t)) :
      (∫ t, a t*⟪df t,p⟫ ∂τ) = -(∫ t, a t*⟪f t,dp⟫ ∂τ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [h] with t ht
    change a t*⟪df t,spatialTestL2 φ⟫ = -(a t*⟪f t,dp⟫)
    rw [ht φ]
    ring
  have hOriginal := congrArg (fun y : HilbertSpatialL2 E => ⟪y,dp⟫)
    (H1_weak_time_test hT hGraph χ)
  change ⟪(∫ t, d t • u t ∂τ)+(∫ t, χ t • v t ∂τ),dp⟫ = ⟪0,dp⟫ at hOriginal
  rw [inner_add_left,inner_zero_left,timeIntegral_smul_inner u hd dp,
    timeIntegral_smul_inner v hc dp] at hOriginal
  change ⟪(∫ t, d t • du t ∂τ)+(∫ t, χ t • dv t ∂τ),p⟫ = ⟪0,p⟫
  rw [inner_add_left,inner_zero_left,timeIntegral_smul_inner du hd p,
    timeIntegral_smul_inner dv hc p,hPair u du hu,hPair v dv hv]
  linarith only [hOriginal]

/-- The weak spatial derivative of two continuous L² trajectories holds
on the whole closed time interval if it holds almost everywhere. -/
theorem traceToLp_isSpatialWeakDerivative {T : ℝ} (hT : 0 < T) {e : Space}
    (W Z : Trace T (HilbertSpatialL2 E))
    (h : ∀ᵐ t ∂timeMeasure T,
      IsSpatialWeakDerivative e (traceToLp hT.le W t) (traceToLp hT.le Z t))
    (t : Icc (0:ℝ) T) :
    IsSpatialWeakDerivative e (W t) (Z t) := by
  intro φ
  let a := traceExtension hT.le W
  let b := traceExtension hT.le Z
  let p := spatialTestL2 φ
  let dp := spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)
  have ha : Continuous a := W.continuous.comp continuous_projIcc
  have hb : Continuous b := Z.continuous.comp continuous_projIcc
  have hEq : (fun s => ⟪b s,p⟫) =ᵐ[timeMeasure T] fun s => -⟪a s,dp⟫ := by
    filter_upwards [h,traceToLp_ae hT.le W,traceToLp_ae hT.le Z] with s hs h₁ h₂
    change ⟪b s,p⟫ = -⟪a s,dp⟫
    rw [show a s = _ from h₁.symm, show b s = _ from h₂.symm]
    exact hs φ
  have hI : (fun s => ⟪b s,p⟫) =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)]
      fun s => -⟪a s,dp⟫ := by rwa [← restrict_Ioc_eq_restrict_Icc]
  have hPoint := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne hI
    (hb.inner continuous_const).continuousOn (ha.inner continuous_const).neg.continuousOn t.property
  simpa only [a,b,p,dp,traceExtension,projIcc_of_mem hT.le t.property,Subtype.eta] using hPoint

/-- The continuous traces of two time H¹ graphs preserve the spatial derivative. -/
theorem trace_isSpatialWeakDerivative {T : ℝ} (hT : 0 < T) {e : Space}
    (W Z : H1 (E := HilbertSpatialL2 E) T)
    (h : ∀ᵐ t ∂timeMeasure T,
      IsSpatialWeakDerivative e ((W : Graph T (HilbertSpatialL2 E)).fst t)
        ((Z : Graph T (HilbertSpatialL2 E)).fst t))
    (t : Icc (0:ℝ) T) :
    IsSpatialWeakDerivative e (trace hT W t) (trace hT Z t) :=
  traceToLp_isSpatialWeakDerivative hT _ _ (by simpa only [trace_toLp] using h) t

end ChaplyginBlowup.TimeSobolev
