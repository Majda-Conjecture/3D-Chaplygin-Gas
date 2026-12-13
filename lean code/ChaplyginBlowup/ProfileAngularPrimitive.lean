import ChaplyginBlowup.AngleProfile
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual periodic inverse of the angular derivative on a continuous
zero-mean profile, with its normalization fixed by integration. -/

noncomputable section

open Set MeasureTheory

namespace ChaplyginBlowup.Angle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def averageOf (P : ℝ) (u : ℝ → E) : E := P⁻¹ • ∫ s in 0..P, u s

def normalizedPrimitive (P : ℝ) (u : ℝ → E) (θ : ℝ) : E :=
  (∫ s in 0..θ, u s) - averageOf P (fun r => ∫ s in 0..r, u s)

theorem normalizedPrimitive_hasDerivAt (P : ℝ) {u : ℝ → E}
    (hu : Continuous u) (θ : ℝ) :
    HasDerivAt (normalizedPrimitive P u) (u θ) θ :=
  ((hu.integral_hasStrictDerivAt 0 θ).hasDerivAt).sub_const _

theorem normalizedPrimitive_periodic {P : ℝ} (hP : 0 < P) {u : ℝ → E}
    (hu : Continuous u) (hPer : Function.Periodic u P) (hZero : averageOf P u = 0) :
    Function.Periodic (normalizedPrimitive P u) P := by
  have hI : (∫ s in 0..P, u s) = 0 := by
    have h := congrArg (P • ·) hZero
    simpa only [averageOf,smul_smul,mul_inv_cancel₀ hP.ne',one_smul,smul_zero] using h
  intro θ
  unfold normalizedPrimitive
  rw [hPer.intervalIntegral_add_eq_add 0 θ
    (fun a b => hu.intervalIntegrable a b),zero_add,hI,add_zero]

theorem averageOf_normalizedPrimitive {P : ℝ} (hP : 0 < P) {u : ℝ → E} (hu : Continuous u) :
    averageOf P (normalizedPrimitive P u) = 0 := by
  let f (r : ℝ) := ∫ s in 0..r, u s
  have hf : Continuous f := continuous_iff_continuousAt.2 fun r =>
    ((hu.integral_hasStrictDerivAt 0 r).hasDerivAt).continuousAt
  change P⁻¹ • (∫ s in 0..P, f s-averageOf P f) = 0
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,averageOf,smul_smul,mul_inv_cancel₀ hP.ne',one_smul,
    sub_self,smul_zero]

theorem normalizedPrimitive_norm_le {P M : ℝ} (hP : 0 < P) {u : ℝ → E}
    (hu : Continuous u) (hPer : Function.Periodic u P) (hZero : averageOf P u = 0)
    (hM : ∀ θ, ‖u θ‖ ≤ M) (θ : ℝ) :
    ‖normalizedPrimitive P u θ‖ ≤ 2 * P * M := by
  let F (r : ℝ) := ∫ s in 0..r, u s
  have hM₀ : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0)
  have hF (r : ℝ) (hr : r ∈ Icc 0 P) : ‖F r‖ ≤ P * M := by
    have hb : ‖F r‖ ≤ M * |r - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hM s)
    rw [sub_zero,abs_of_nonneg hr.1,mul_comm M r] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hr.2 hM₀)
  have hMean : ‖averageOf P F‖ ≤ P * M := by
    have hb : ‖∫ r in 0..P, F r‖ ≤ (P * M) * |P - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => by
        rw [uIoc_of_le hP.le] at hr
        exact hF r ⟨hr.1.le,hr.2⟩)
    rw [sub_zero,abs_of_pos hP] at hb
    rw [averageOf,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hP.le)]
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hP.le)).trans_eq (by field_simp)
  obtain ⟨r,hr,he⟩ := (normalizedPrimitive_periodic hP hu hPer hZero).exists_mem_Ioc hP θ 0
  rw [zero_add] at hr
  rw [he]
  change ‖F r - averageOf P F‖ ≤ 2 * P * M
  exact ((norm_sub_le _ _).trans (add_le_add (hF r ⟨hr.1.le,hr.2⟩) hMean)).trans_eq (by ring)

end ChaplyginBlowup.Angle
