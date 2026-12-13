import ChaplyginBlowup.TimeZeroEndpoint
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The fixed mean-zero space of time derivatives of two-endpoint tests. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Interval ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ}

private instance finiteTimeMeasure (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by simp [timeMeasure, Real.volume_Ioc]⟩

/-- A constant path in the actual time Hilbert space. -/
def timeConstant (T : ℝ) : E →L[ℝ] TimeL2 T E := Lp.constL 2 (timeMeasure T) ℝ

omit [CompleteSpace E] in
theorem timeConstant_ae (e : E) : (timeConstant T e : ℝ → E) =ᵐ[timeMeasure T] fun _ => e :=
  Lp.coeFn_const 2 (timeMeasure T) e

theorem totalTimeIntegral_timeConstant (hT : 0 ≤ T) (e : E) :
    totalTimeIntegral hT (timeConstant T e) = T • e := by
  rw [totalTimeIntegral_apply, intervalIntegral.integral_of_le hT]
  change (∫ t, timeConstant T e t ∂timeMeasure T) = T • e
  rw [integral_congr_ae (timeConstant_ae e), integral_const]
  simp only [timeMeasure, Measure.restrict_apply_univ, measureReal_def, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hT]

theorem inner_timeConstant_left (hT : 0 ≤ T) (e : E) (v : TimeL2 T E) :
    ⟪timeConstant T e,v⟫ = ⟪e,totalTimeIntegral hT v⟫ := by
  have hv : Integrable (v : ℝ → E) (timeMeasure T) :=
    memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent (by norm_num))
  rw [L2.inner_def, totalTimeIntegral_apply, intervalIntegral.integral_of_le hT]
  calc
    _ = ∫ t, ⟪e, v t⟫ ∂timeMeasure T :=
      integral_congr_ae ((timeConstant_ae e).mono fun t ht => congrArg (fun a : E => ⟪a,v t⟫) ht)
    _ = _ := (innerSL ℝ e).integral_comp_comm hv

/-- Subtract the mean in the genuine Hilbert space of time paths. -/
def timeMeanZeroProjection (hT : 0 ≤ T) : TimeL2 T E →L[ℝ] TimeL2 T E :=
  1 - (timeConstant T).comp (T⁻¹ • totalTimeIntegral hT)

theorem timeMeanZeroProjection_eq_starProjection (hT : 0 < T) :
    (timeMeanZeroProjection (E := E) hT.le : TimeL2 T E →L[ℝ] _) =
      (totalTimeIntegral (E := E) hT.le).ker.starProjection := by
  let I := totalTimeIntegral (E := E) hT.le
  let P := timeMeanZeroProjection (E := E) hT.le
  apply ContinuousLinearMap.ext
  intro u
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change I (u - timeConstant T (T⁻¹ • I u)) = 0
    rw [map_sub, totalTimeIntegral_timeConstant hT.le, smul_smul, mul_inv_cancel₀ hT.ne', one_smul, sub_self]
  · intro w hw
    change I w = 0 at hw
    change ⟪u - (u - timeConstant T (T⁻¹ • I u)), w⟫ = 0
    rw [sub_sub_cancel, inner_timeConstant_left hT.le, hw, inner_zero_right]

/-- Bochner integration up to the current time. -/
def timeForwardIntegral (hT : 0 ≤ T) : TimeL2 T E →L[ℝ] TimeL2 T E :=
  (traceToLp hT).comp (primitiveTrace hT)

theorem timeForwardIntegral_mem_H10 (hT : 0 < T) (d : TimeL2 T E)
    (hd : totalTimeIntegral hT.le d = 0) :
    WithLp.toLp 2 (timeForwardIntegral hT.le d,d) ∈ H10 (E := E) T :=
  primitiveGraph_mem_H10_of_zero_integral hT d hd

theorem H10_eq_forwardIntegralGraph (hT : 0 < T) (w : H10 (E := E) T) :
    let z := (w : Graph T E)
    totalTimeIntegral hT.le z.snd = 0 ∧ z.fst = timeForwardIntegral hT.le z.snd := by
  intro z
  obtain ⟨h0,h1⟩ := H10_trace_endpoints hT w
  have h := trace_sub_eq_integral hT (H10InH1 T w) (leftEndpoint hT.le) (rightEndpoint hT.le) hT.le
  rw [h0,h1,sub_self] at h
  have hz : z = primitiveGraph hT.le z.snd := H1_eq_primitiveGraph_of_left_zero hT (H10InH1 T w) h0
  exact ⟨(totalTimeIntegral_apply hT.le _).trans h.symm, congrArg (fun x : Graph T E => x.fst) hz⟩

theorem timeForwardIntegral_meanZero_norm_le (hT : 0 < T) :
    ‖(timeForwardIntegral (E := E) hT.le).comp (timeMeanZeroProjection hT.le)‖ ≤ T / Real.pi := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hT.le Real.pi_pos.le)
  intro u
  rw [comp_apply]
  let d := timeMeanZeroProjection hT.le u
  have hMem : d ∈ (totalTimeIntegral hT.le).ker := by
    change timeMeanZeroProjection hT.le u ∈ _
    rw [timeMeanZeroProjection_eq_starProjection hT]
    exact Submodule.starProjection_apply_mem _ _
  have hd : totalTimeIntegral hT.le d = 0 := hMem
  have hP : ‖d‖ ≤ ‖u‖ := by
    change ‖timeMeanZeroProjection hT.le u‖ ≤ ‖u‖
    rw [timeMeanZeroProjection_eq_starProjection hT]
    exact Submodule.norm_starProjection_apply_le _ _
  exact (H10_poincare hT (timeForwardIntegral_mem_H10 hT d hd)).trans
    (mul_le_mul_of_nonneg_left hP (div_nonneg hT.le Real.pi_pos.le))

end ChaplyginBlowup.TimeSobolev
