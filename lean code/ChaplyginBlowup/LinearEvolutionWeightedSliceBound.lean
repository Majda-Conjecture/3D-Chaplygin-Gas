import ChaplyginBlowup.LinearEvolutionWeightedForcingIntegral
import ChaplyginBlowup.L2SliceIntegralNorm

/-! Apply the pointwise relative propagator estimate to the same paths
in the measured space of labels and angles. The time integral keeps the
spatial norm inside it, as required by the weighted estimate. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal Interval
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup ChaplyginBlowup.TimeSobolev

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace L] {ν : Measure L} [SFinite ν] [IsSeparable ν]
  {T : ℝ} {hT : 0 ≤ T}

set_option maxHeartbeats 4200000 in
theorem normSlice_le_of_relative_propagator
    (B : L → Trace T (E →L[ℝ] E)) (U : ∀ x : L, Evolution T hT (B x))
    (f : L → Trace T E) (g : Trace T ℝ) (hg : ∀ t, 0 < g t) (a : L → ℝ → E)
    (ha : ∀ (x : L) (t : Icc (0:ℝ) T), HasDerivWithinAt (a x)
      (B x t (a x t)+f x t) (Icc 0 T) (t:ℝ))
    (s t : Icc (0:ℝ) T) (hst : s ≤ t) {K : ℝ} (hK : 0 ≤ K)
    (hProp : ∀ (x : L) (r : Icc (0:ℝ) T), s ≤ r → r ≤ t →
      ‖(U x).propagator t r‖ ≤ K*g t/g r)
    (hInitial : MemLp (fun x => (g s)⁻¹ • a x s) 2 ν)
    (hFinal : AEStronglyMeasurable (fun x => (g t)⁻¹ • a x t) ν)
    (hF : MemLp (fun z : ℝ × L => ‖traceExtension hT (f z.2) z.1‖/traceExtension hT g z.1)
      2 ((volume.restrict (Icc (s:ℝ) (t:ℝ))).prod ν)) :
    MemLp (fun x => (g t)⁻¹ • a x t) 2 ν ∧
      lpNorm (fun x => (g t)⁻¹ • a x t) 2 ν ≤ K*(lpNorm (fun x => (g s)⁻¹ • a x s) 2 ν+
        ∫ r in Icc (s:ℝ) (t:ℝ), lpNorm
          (fun x => ‖traceExtension hT (f x) r‖/traceExtension hT g r) 2 ν) := by
  let μ : Measure ℝ := volume.restrict (Icc (s:ℝ) (t:ℝ))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  let F (z : ℝ × L) := ‖traceExtension hT (f z.2) z.1‖/traceExtension hT g z.1
  let V (x : L) := ∫ r, F (r,x) ∂μ
  obtain ⟨hV,hVBound⟩ := lpNorm_integral_le_integral_sliceNorm (F := F) hF
  let A (x : L) := (g s)⁻¹ • a x s
  let W (x : L) := (g t)⁻¹ • a x t
  let C := K • ((fun x => ‖A x‖)+V)
  have hC : MemLp C 2 ν := (hInitial.norm.add hV).const_smul K
  have hP (x : L) : ‖W x‖ ≤ C x := by
    have h := (U x).path_div_weight_le_integral_of_relative_propagator
      (f x) g hg (a x) (ha x) s t hst (hProp x)
    have hI : (∫ r in (s:ℝ)..(t:ℝ), F (r,x)) = V x := by
      change _ = ∫ r in Icc (s:ℝ) (t:ℝ), F (r,x)
      rw [intervalIntegral.integral_of_le (show (s:ℝ) ≤ (t:ℝ) from hst),
        integral_Icc_eq_integral_Ioc]
    change ‖(g t)⁻¹ • a x t‖ ≤ K*(‖(g s)⁻¹ • a x s‖+V x)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hg t).le),
      Real.norm_of_nonneg (inv_nonneg.mpr (hg s).le),inv_mul_eq_div,inv_mul_eq_div]
    exact h.trans_eq (congrArg (fun z => K*(‖a x s‖/g s+z)) hI)
  have hW : MemLp W 2 ν := hC.of_le hFinal (Filter.Eventually.of_forall fun x =>
    (hP x).trans (le_abs_self (C x)))
  refine ⟨hW,(lpNorm_mono_real hC hP).trans ?_⟩
  rw [show C = K • ((fun x => ‖A x‖)+V) from rfl, lpNorm_const_smul,
    show (↑‖K‖₊ : ℝ) = K from Real.norm_of_nonneg hK]
  apply mul_le_mul_of_nonneg_left _ hK
  have hAdd := lpNorm_add_le (g := V) hInitial.norm (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [lpNorm_norm hInitial.1] at hAdd
  exact hAdd.trans (add_le_add le_rfl hVBound)

end EulerLinearDuhamel.Evolution
