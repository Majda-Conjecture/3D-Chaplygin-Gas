import ChaplyginBlowup.SobolevData
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The real-order estimate of the seed data uses Hölder on the same
normalized Fourier measure as the manuscript's Sobolev norm. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace ChaplyginBlowup

/-- Interpolate the exact initial Fourier norms between order zero and
a specified higher order. This also applies componentwise to velocity. -/
theorem hsSq_interpolate_zero {s m : ℝ} (hs : 0 < s) (hsm : s < m)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    hsSq s f ≤ (hsSq 0 f)^(1-s/m)*(hsSq m f)^(s/m) := by
  let a := s/m
  have hm : 0 < m := hs.trans hsm
  have ha : 0 < a := div_pos hs hm
  have ha₁ : a < 1 := (div_lt_one hm).2 hsm
  have hb : 0 < 1-a := sub_pos.mpr ha₁
  let μ := ENNReal.ofReal (((2*Real.pi)^3)⁻¹) • (volume : Measure Space)
  let w (x : Space) := 1+‖x‖^2
  let F (k : ℝ) (x : Space) := ENNReal.ofReal ((w x)^k*‖fourier f x‖^2)
  obtain ⟨g,hg⟩ := fourier_schwartz hf hc
  have hFourier : Continuous (fourier f) := by
    rw [← funext hg]
    exact g.continuous
  have hw (x : Space) : 0 < w x := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hF (k : ℝ) : Continuous (F k) :=
    ENNReal.continuous_ofReal.comp (((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun x => Or.inl (hw x).ne')).mul (hFourier.norm.pow 2))
  have hInt (k : ℝ) : (∫⁻ x, F k x ∂μ) = hsSq k f := by
    dsimp only [μ]
    rw [lintegral_smul_measure]
    rfl
  have he (x : Space) : F s x = (F 0 x)^(1-a)*(F m x)^a := by
    have hn : 0 ≤ ‖fourier f x‖^2 := sq_nonneg _
    have hw' : 0 ≤ (w x)^m := Real.rpow_nonneg (hw x).le _
    have hma : m*a = s := by dsimp only [a]; field_simp <;> ring
    change ENNReal.ofReal ((w x)^s*‖fourier f x‖^2) =
      ENNReal.ofReal ((w x)^(0:ℝ)*‖fourier f x‖^2)^(1-a)*
        ENNReal.ofReal ((w x)^m*‖fourier f x‖^2)^a
    rw [Real.rpow_zero,one_mul,ENNReal.ofReal_rpow_of_nonneg hn hb.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hw' hn) ha.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hn _)]
    congr 1
    rw [Real.mul_rpow hw' hn,← Real.rpow_mul (hw x).le,hma]
    rw [show (‖fourier f x‖^2)^(1-a)*((w x)^s*(‖fourier f x‖^2)^a) =
      (w x)^s*((‖fourier f x‖^2)^(1-a)*(‖fourier f x‖^2)^a) by ring,
      ← Real.rpow_add_of_nonneg hn hb.le ha.le,sub_add_cancel,Real.rpow_one]
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.one_sub_inv_inv ha ha₁)
    ((ENNReal.continuous_rpow_const (y := 1-a)).comp (hF 0)).measurable.aemeasurable
    ((ENNReal.continuous_rpow_const (y := a)).comp (hF m)).measurable.aemeasurable
  change (∫⁻ x, (F 0 x)^(1-a)*(F m x)^a ∂μ) ≤
    (∫⁻ x, ((F 0 x)^(1-a))^(1-a)⁻¹ ∂μ)^(1/(1-a)⁻¹) *
    (∫⁻ x, ((F m x)^a)^a⁻¹ ∂μ)^(1/a⁻¹) at hHolder
  simp only [← ENNReal.rpow_mul,mul_inv_cancel₀ hb.ne',mul_inv_cancel₀ ha.ne',
    ENNReal.rpow_one,one_div,inv_inv,hInt] at hHolder
  rw [← hInt s]
  simpa only [← he] using hHolder

theorem hsSq_interpolate_frequency {s m L : ℝ} (hs : 0 < s) (hsm : s < m)
    (hL : 0 < L) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {A : ℝ≥0∞} (h₀ : hsSq 0 f ≤ A)
    (hₘ : hsSq m f ≤ A*(ENNReal.ofReal L)^(2*m)) :
    hsSq s f ≤ A*(ENNReal.ofReal L)^(2*s) := by
  let a := s/m
  have hm : 0 < m := hs.trans hsm
  have ha : 0 < a := div_pos hs hm
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hm).2 hsm.le)
  refine (hsSq_interpolate_zero hs hsm hf hc).trans <|
    (mul_le_mul' (ENNReal.rpow_le_rpow h₀ hb) (ENNReal.rpow_le_rpow hₘ ha.le)).trans_eq ?_
  change A^(1-a)*(A*(ENNReal.ofReal L)^(2*m))^a = _
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le,← ENNReal.rpow_mul,← mul_assoc,
    ← ENNReal.rpow_add_of_nonneg (1-a) a hb ha.le,sub_add_cancel,ENNReal.rpow_one]
  have he : 2*m*a = 2*s := by dsimp only [a]; field_simp <;> ring
  rw [he]

end ChaplyginBlowup
