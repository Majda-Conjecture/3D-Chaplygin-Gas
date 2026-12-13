import ChaplyginBlowup.TimeSobolevTrace
import ChaplyginBlowup.FiniteL2Diagonal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Read the actual word traces together in the Euclidean norm required
by the manuscript, with the exact sum of squared time norms. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ENNReal Interval
namespace ChaplyginBlowup.TimeSobolev

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def finiteL2Trace {T : ℝ} (u : ι → Trace T E) : Trace T (FiniteL2Array ι E) :=
  ⟨fun t => WithLp.toLp 2 (fun i => u i t),
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => E)).symm.continuous.comp
      (continuous_pi fun i => (u i).continuous)⟩

omit [Fintype ι] in
@[simp] theorem finiteL2Trace_apply {T : ℝ} (u : ι → Trace T E) (t : Icc (0:ℝ) T) (i : ι) :
    finiteL2Trace u t i = u i t := rfl

set_option maxHeartbeats 2300000 in
theorem finiteL2Trace_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T) (u : ι → Trace T E)
    (t : Icc (0:ℝ) T) (v : ι → E)
    (h : ∀ i, HasDerivWithinAt (traceExtension hT (u i)) (v i) (Icc 0 T) (t:ℝ)) :
    HasDerivWithinAt (traceExtension hT (finiteL2Trace u)) (WithLp.toLp 2 v) (Icc 0 T) (t:ℝ) := by
  let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => E)).symm.toContinuousLinearMap
  have hd : HasDerivWithinAt (fun r i => traceExtension hT (u i) r) v (Icc 0 T) (t:ℝ) :=
    hasDerivWithinAt_pi.mpr h
  exact C.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) hd

set_option maxHeartbeats 4400000 in
theorem norm_sq_traceToLp_finiteL2Trace {T : ℝ} (hT : 0 ≤ T) (u : ι → Trace T E) :
    ‖traceToLp hT (finiteL2Trace u)‖^2 = ∑ i, ‖traceToLp hT (u i)‖^2 := by
  have hInt (i : ι) : IntervalIntegrable (fun r => ‖traceExtension hT (u i) r‖^2) volume 0 T :=
    (((u i).continuous.comp continuous_projIcc).norm.pow 2).intervalIntegrable 0 T
  calc
    _ = ∫ r in (0:ℝ)..T, ‖traceExtension hT (finiteL2Trace u) r‖^2 :=
      timeL2_norm_sq_of_ae hT (traceToLp_ae hT (finiteL2Trace u))
    _ = ∫ r in (0:ℝ)..T, ∑ i, ‖traceExtension hT (u i) r‖^2 := by
      apply intervalIntegral.integral_congr
      intro r _
      change ‖finiteL2Trace u (projIcc 0 T hT r)‖^2 = ∑ i, ‖u i (projIcc 0 T hT r)‖^2
      simpa only [finiteL2Trace_apply] using
        PiLp.norm_sq_eq_of_L2 (fun _ : ι => E) (finiteL2Trace u (projIcc 0 T hT r))
    _ = ∑ i, ∫ r in (0:ℝ)..T, ‖traceExtension hT (u i) r‖^2 :=
      intervalIntegral.integral_finsetSum (fun i _ => hInt i)
    _ = _ := Finset.sum_congr rfl fun i _ =>
      (timeL2_norm_sq_of_ae hT (traceToLp_ae hT (u i))).symm

set_option maxHeartbeats 1700000 in
theorem norm_finiteL2Trace_le_of_component_history_bound {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (u f : ι → Trace T E) (h : ∀ i, ‖u i‖ ≤ K*‖traceToLp hT (f i)‖) :
    ‖finiteL2Trace u‖ ≤ K*‖traceToLp hT (finiteL2Trace f)‖ := by
  have hNR : 0 ≤ K*‖traceToLp hT (finiteL2Trace f)‖ := mul_nonneg hK (norm_nonneg _)
  apply (ContinuousMap.norm_le _ hNR).2
  intro t
  apply (sq_le_sq₀ (norm_nonneg _) hNR).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,norm_sq_traceToLp_finiteL2Trace,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [finiteL2Trace_apply,← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mpr
    (((u i).norm_coe_le_norm t).trans (h i))

theorem finiteL2Trace_hasDerivWithinAt_forced {T : ℝ} (hT : 0 ≤ T)
    (B : Trace T (E →L[ℝ] E)) (u f : ι → Trace T E) (t : Icc (0:ℝ) T)
    (h : ∀ i, HasDerivWithinAt (traceExtension hT (u i)) (B t (u i t)+f i t) (Icc 0 T) (t:ℝ)) :
    HasDerivWithinAt (traceExtension hT (finiteL2Trace u))
      (finiteL2Diagonal ι (B t) (finiteL2Trace u t)+finiteL2Trace f t) (Icc 0 T) (t:ℝ) := by
  apply (finiteL2Trace_hasDerivWithinAt hT u t (fun i => B t (u i t)+f i t) h).congr_deriv
  apply PiLp.ext
  intro i
  rfl

end ChaplyginBlowup.TimeSobolev
