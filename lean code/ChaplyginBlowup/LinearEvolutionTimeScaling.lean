import ChaplyginBlowup.OpenAIGeometry.LinearDuhamel
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Rescale the actual two-time evolution by the manuscript's change from
physical time to slow time. Keep its original columns and inverse maps. -/

noncomputable section

open Set ContinuousLinearMap
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Send physical time `t` to the slow time `μ * t`. -/
def slowTimeIndex {T μ : ℝ} (hμ : 0 ≤ μ) (t : Icc (0:ℝ) T) : Icc (0:ℝ) (μ*T) :=
  ⟨μ*t,mul_nonneg hμ t.property.1,mul_le_mul_of_nonneg_left t.property.2 hμ⟩

theorem continuous_slowTimeIndex {T μ : ℝ} (hμ : 0 ≤ μ) :
    Continuous (slowTimeIndex (T := T) hμ) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- The physical-time coefficient is the slow coefficient times `μ`. -/
def slowTimeCoefficient {T μ : ℝ} (hμ : 0 ≤ μ) (B : Trace (μ*T) (E →L[ℝ] E)) :
    Trace T (E →L[ℝ] E) :=
  ⟨fun t => μ • B (slowTimeIndex hμ t),
    (B.continuous.comp (continuous_slowTimeIndex hμ)).const_smul μ⟩

set_option maxHeartbeats 2700000 in
def ofSlowTime {T μ : ℝ} (hT : 0 ≤ T) (hμ : 0 ≤ μ) {B : Trace (μ*T) (E →L[ℝ] E)}
    (U : Evolution (μ*T) (mul_nonneg hμ hT) B) : Evolution T hT (slowTimeCoefficient hμ B) := by
  let q := slowTimeIndex (T := T) hμ
  let Q : C(Icc (0:ℝ) T,Icc (0:ℝ) (μ*T)) := ⟨q,continuous_slowTimeIndex hμ⟩
  let V := U.forward.comp Q
  let hS := mul_nonneg hμ hT
  refine ⟨V,U.backward.comp Q,fun t => U.forward_backward (q t),fun t => U.backward_forward (q t),?_⟩
  intro t
  have hMaps : MapsTo (fun r : ℝ => μ*r) (Icc 0 T) (Icc 0 (μ*T)) :=
    fun r hr => (q ⟨r,hr⟩).property
  have hInner : HasDerivAt (fun r : ℝ => μ*r) μ (t:ℝ) := by
    simpa only [id,mul_one] using (hasDerivAt_id (t:ℝ)).const_mul μ
  have h := (U.derivative (q t)).scomp (t:ℝ) hInner.hasDerivWithinAt hMaps
  have hValue (r : ℝ) (hr : r ∈ Icc 0 T) :
      traceExtension hT V r = traceExtension hS U.forward (μ*r) := by
    change V (projIcc 0 T hT r) = U.forward (projIcc 0 (μ*T) hS (μ*r))
    rw [projIcc_of_mem hT hr,projIcc_of_mem hS (hMaps hr)]
    rfl
  have hDerivative := h.congr hValue (hValue t t.property)
  apply hDerivative.congr_deriv
  change μ • (B (q t)).comp (U.forward (q t)) = (μ • B (q t)).comp (U.forward (q t))
  rw [smul_comp]

theorem ofSlowTime_propagator {T μ : ℝ} (hT : 0 ≤ T) (hμ : 0 ≤ μ)
    {B : Trace (μ*T) (E →L[ℝ] E)} (U : Evolution (μ*T) (mul_nonneg hμ hT) B)
    (s t : Icc (0:ℝ) T) :
    (U.ofSlowTime hT hμ).propagator t s = U.propagator (slowTimeIndex hμ t) (slowTimeIndex hμ s) := rfl

end EulerLinearDuhamel.Evolution
