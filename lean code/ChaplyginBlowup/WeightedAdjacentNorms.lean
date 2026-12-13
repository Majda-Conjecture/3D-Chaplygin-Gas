import ChaplyginBlowup.WeightedDirectionalInterpolation
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Hölder's inequality for the weighted integration by parts.
The product-of-powers argument follows OpenAI's
NavierStokes/R3/WeightedInterpolation.lean (revision f9e8bc5).
Using the Hölder triples in extended exponents also includes the
endpoint with an essential supremum. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup

abbrev densityMeasure (w : Space → ℝ) : Measure Space :=
  volume.withDensity fun x => ENNReal.ofReal (w x)

private theorem integral_densityMeasure {w : Space → ℝ} (hw : Continuous w)
    (hw₀ : ∀ x, 0 ≤ w x) (F : Space → ℝ) :
    (∫ x, F x ∂densityMeasure w) = ∫ x, w x*F x := by
  rw [densityMeasure,integral_withDensity_eq_integral_toReal_smul
    (hw.measurable.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change (ENNReal.ofReal (w x)).toReal • F x = w x*F x
    rw [ENNReal.toReal_ofReal (hw₀ x),smul_eq_mul])

private theorem lpNorm_mul_le_holder {a b : Space → ℝ} {μ : Measure Space}
    {r s t : ℝ≥0∞} [ENNReal.HolderTriple r s t] (ha : MemLp a r μ) (hb : MemLp b s μ) :
    lpNorm (fun x => a x*b x) t μ ≤ lpNorm a r μ*lpNorm b s μ := by
  have hab : MemLp (fun x => a x*b x) t μ := hb.mul' ha
  have h := eLpNorm_smul_le_mul_eLpNorm (p := r) (q := s) (r := t) hb.1 ha.1
  simp only [Pi.smul_def,smul_eq_mul] at h
  rw [← toReal_eLpNorm hab.1,← toReal_eLpNorm ha.1,← toReal_eLpNorm hb.1,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top ha.2 hb.2).ne h

private theorem holderConjugate_power {p : ℝ} (hp : 2 < p) :
    ENNReal.HolderConjugate (ENNReal.ofReal (p/2)) (ENNReal.ofReal (p/(p-2))) := by
  have hP : 0 < p := by linarith
  have hQ : 0 < p-2 := sub_pos.mpr hp
  rw [ENNReal.holderConjugate_iff,← ENNReal.ofReal_inv_of_pos (half_pos hP),
    ← ENNReal.ofReal_inv_of_pos (div_pos hP hQ),
    ← ENNReal.ofReal_add (inv_nonneg.mpr (half_pos hP).le) (inv_nonneg.mpr (div_pos hP hQ).le)]
  rw [show (p/2)⁻¹+(p/(p-2))⁻¹ = 1 by
    rw [inv_div,inv_div]
    field_simp [hP.ne']
    <;> ring, ENNReal.ofReal_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem integral_mul_normPower_le {a b : Space → ℝ} {u : Space → E} {μ : Measure Space}
    {p : ℝ} (hp : 2 < p) {r s : ℝ≥0∞}
    [ENNReal.HolderTriple r s (ENNReal.ofReal (p/2))]
    (ha : MemLp a r μ) (hb : MemLp b s μ) (hu : MemLp u (ENNReal.ofReal p) μ)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) :
    (∫ x, a x*(‖u x‖^(p-2)*b x) ∂μ) ≤
      lpNorm a r μ*lpNorm b s μ*lpNorm u (ENNReal.ofReal p) μ^(p-2) := by
  let P := ENNReal.ofReal (p/2)
  let Q := ENNReal.ofReal (p/(p-2))
  let F (x : Space) := a x*b x
  let C (x : Space) := ‖u x‖^(p-2)
  have hPQ : ENNReal.HolderConjugate P Q := holderConjugate_power hp
  letI : ENNReal.HolderConjugate P Q := hPQ
  have hq : 0 < p-2 := sub_pos.mpr hp
  have hP : 0 < p := by linarith
  have hMul : Q*ENNReal.ofReal (p-2) = ENNReal.ofReal p := by
    dsimp only [Q]
    rw [← ENNReal.ofReal_mul (div_pos hP hq).le,div_mul_cancel₀ _ hq.ne']
  have hPow : eLpNorm C Q μ = eLpNorm u (ENNReal.ofReal p) μ^(p-2) :=
    (eLpNorm_norm_rpow (p := Q) u hq).trans (by rw [hMul])
  have hC : MemLp C Q μ := by
    refine ⟨(hu.1.norm.aemeasurable.pow_const (p-2)).aestronglyMeasurable,?_⟩
    rw [hPow]
    exact ENNReal.rpow_lt_top_of_nonneg hq.le hu.eLpNorm_ne_top
  have hF : MemLp F P μ := hb.mul' ha
  have hFC : MemLp (fun x => F x*C x) 1 μ := hC.mul' hF
  have hCN : lpNorm C Q μ = lpNorm u (ENNReal.ofReal p) μ^(p-2) := by
    rw [← toReal_eLpNorm hC.1,hPow,← ENNReal.toReal_rpow,toReal_eLpNorm hu.1]
  calc
    _ = lpNorm (fun x => F x*C x) 1 μ := by
      rw [lpNorm_one_eq_integral_norm hFC.1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change a x*(‖u x‖^(p-2)*b x) = ‖a x*b x*‖u x‖^(p-2)‖
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (ha₀ x) (hb₀ x))
        (Real.rpow_nonneg (norm_nonneg _) _))]
      ring
    _ ≤ lpNorm F P μ*lpNorm C Q μ := lpNorm_mul_le_holder hF hC
    _ ≤ _ := by
      rw [hCN]
      exact mul_le_mul_of_nonneg_right (lpNorm_mul_le_holder ha hb)
        (Real.rpow_nonneg lpNorm_nonneg _)

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

set_option maxHeartbeats 6500000 in
/-- A neighboring-norm estimate for a true directional derivative. The
measure is fixed across the three exponents, including at infinity. -/
theorem weighted_directional_lpNorm_sq_le
    {g : Space → E} (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hw₀ : ∀ x, 0 ≤ w x)
    (d : Space) {L p : ℝ} (hL : 0 ≤ L) (hp : 2 < p)
    (hDw : ∀ x, ‖directional d w x‖ ≤ L*w x)
    {r s : ℝ≥0∞} [ENNReal.HolderTriple r s (ENNReal.ofReal (p/2))]
    (hs : 1 ≤ s) :
    lpNorm (directional d g) (ENNReal.ofReal p) (densityMeasure w)^2 ≤
      lpNorm g r (densityMeasure w)*
        ((p-1)*lpNorm (directional d (directional d g)) s (densityMeasure w)+
          L*lpNorm (directional d g) s (densityMeasure w)) := by
  let μ := densityMeasure w
  letI : IsLocallyFiniteMeasure μ :=
    IsLocallyFiniteMeasure.withDensity_ofReal (μ := volume) hw.continuous
  let u := directional d g
  let du := directional d u
  let A (x : Space) := ‖g x‖
  let B (x : Space) := (p-1)*‖du x‖+L*‖u x‖
  have hu : ContDiff ℝ ∞ u :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ d hg.contDiffOn)
  have hdu : Continuous du :=
    (contDiffOn_univ.mp (directional_contDiffOn isOpen_univ d hu.contDiffOn)).continuous
  have huK : HasCompactSupport u := HasCompactSupport.fderiv_apply ℝ hgK d
  have hduK : HasCompactSupport du := HasCompactSupport.fderiv_apply ℝ huK d
  have hG : MemLp g r μ := hg.continuous.memLp_of_hasCompactSupport hgK
  have hU (t : ℝ≥0∞) : MemLp u t μ := hu.continuous.memLp_of_hasCompactSupport huK
  have hDU : MemLp du s μ := hdu.memLp_of_hasCompactSupport hduK
  have hp₁ : 0 ≤ p-1 := by linarith
  have hB₀ (x : Space) : 0 ≤ B x := add_nonneg (mul_nonneg hp₁ (norm_nonneg _))
    (mul_nonneg hL (norm_nonneg _))
  have hB₁ := hDU.norm.const_smul (p-1)
  have hB₂ := (hU s).norm.const_smul L
  have hB : MemLp B s μ := hB₁.add hB₂
  have hBN : lpNorm B s μ ≤ (p-1)*lpNorm du s μ+L*lpNorm u s μ := by
    change lpNorm ((p-1) • (fun x => ‖du x‖)+L • (fun x => ‖u x‖)) s μ ≤ _
    refine (lpNorm_add_le hB₁ hs).trans_eq ?_
    rw [lpNorm_const_smul,lpNorm_const_smul]
    change ‖p-1‖*lpNorm (fun x => ‖du x‖) s μ+‖L‖*lpNorm (fun x => ‖u x‖) s μ = _
    rw [Real.norm_of_nonneg hp₁,Real.norm_of_nonneg hL,lpNorm_norm hDU.1,lpNorm_norm (hU s).1]
  have hRaw := weighted_directional_rpow_integral_le hg hgK hw hw₀ d hp hDw
  change (∫ x, w x*‖u x‖^p) ≤ ∫ x, w x*(A x*(‖u x‖^(p-2)*B x)) at hRaw
  rw [← integral_densityMeasure hw.continuous hw₀ (fun x => ‖u x‖^p),
    ← integral_densityMeasure hw.continuous hw₀ (fun x => A x*(‖u x‖^(p-2)*B x))] at hRaw
  have hp₀ : 0 < p := by linarith
  have hEq : lpNorm u (ENNReal.ofReal p) μ^p = ∫ x, ‖u x‖^p ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
      (hU (ENNReal.ofReal p)).1,ENNReal.toReal_ofReal hp₀.le,
      ← Real.rpow_mul (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _),
      inv_mul_cancel₀ hp₀.ne',Real.rpow_one]
  have hA : lpNorm A r μ = lpNorm g r μ := lpNorm_norm hG.1 r
  have hEst := hRaw.trans (integral_mul_normPower_le hp hG.norm hB (hU _) (fun _ => norm_nonneg _) hB₀)
  rw [← hEq,hA] at hEst
  let U := lpNorm u (ENNReal.ofReal p) μ
  have hU₀ : 0 ≤ U := lpNorm_nonneg
  change U^2 ≤ _
  by_cases hZ : U = 0
  · rw [hZ,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg lpNorm_nonneg (add_nonneg (mul_nonneg hp₁ lpNorm_nonneg) (mul_nonneg hL lpNorm_nonneg))
  have hFac : U^p = U^2*U^(p-2) := by
    calc
      U^p = U^((2:ℝ)+(p-2)) := by rw [show (2:ℝ)+(p-2) = p by ring]
      _ = U^(2:ℝ)*U^(p-2) := Real.rpow_add_of_nonneg hU₀ (by norm_num) (sub_nonneg.mpr hp.le)
      _ = _ := congrArg (· * U^(p-2)) (Real.rpow_natCast U 2)
  change U^p ≤ _*_*U^(p-2) at hEst
  rw [hFac] at hEst
  have hFactor : 0 < U^(p-2) := Real.rpow_pos_of_pos (lt_of_le_of_ne hU₀ (Ne.symm hZ)) _
  have hCancel : U^2 ≤ lpNorm g r μ*lpNorm B s μ := (mul_le_mul_iff_left₀ hFactor).mp hEst
  exact hCancel.trans (mul_le_mul_of_nonneg_left hBN lpNorm_nonneg)

/-- Interpolation at an intermediate exponent for the undifferentiated
factor, using the same measure at both endpoints. -/
theorem lpNorm_sq_le_of_holder {g : Space → E} {μ : Measure Space}
    {p : ℝ} (hp : 0 < p) {r s : ℝ≥0∞}
    [ENNReal.HolderTriple r s (ENNReal.ofReal (p/2))]
    (hR : MemLp g r μ) (hS : MemLp g s μ) :
    lpNorm g (ENNReal.ofReal p) μ^2 ≤ lpNorm g r μ*lpNorm g s μ := by
  let P := ENNReal.ofReal (p/2)
  let G (x : Space) := ‖g x‖*‖g x‖
  have hG : MemLp G P μ := hS.norm.mul' hR.norm
  have hProduct : P*ENNReal.ofReal 2 = ENNReal.ofReal p := by
    dsimp only [P]
    rw [← ENNReal.ofReal_mul (half_pos hp).le,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hPower : eLpNorm G P μ = eLpNorm g (ENNReal.ofReal p) μ^2 := by
    simpa only [G,pow_two,Real.rpow_two,ENNReal.rpow_two,hProduct] using
      (eLpNorm_norm_rpow (p := P) g (by norm_num : 0 < (2:ℝ)))
  have hEq : lpNorm G P μ = lpNorm g (ENNReal.ofReal p) μ^2 := by
    rw [← toReal_eLpNorm hG.1,hPower,ENNReal.toReal_pow,toReal_eLpNorm hR.1]
  rw [← hEq,← lpNorm_norm hR.1 r,← lpNorm_norm hS.1 s]
  exact lpNorm_mul_le_holder hR.norm hS.norm

end ChaplyginBlowup
