import ChaplyginBlowup.AcousticLinearConjugation
import ChaplyginBlowup.WeightedSpatialInterpolation

/-! The actual weight and its displacement cost for the complete
particle flow. These estimates use the same radial weight as the
conjugated Jacobi equation. -/

noncomputable section

open MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem conjugatingWeight_sq_directional_le (a : ℝ) {R : ℝ} (hR : 0 < R) (d x : Space) :
    ‖directional d (fun y => (conjugatingWeight a R y)^2) x‖ ≤
      (|a|/R*‖d‖)*(conjugatingWeight a R x)^2 := by
  let w := conjugatingWeight a R
  let g := conjugatingLogGradient a R x
  have hw : 0 < w x := conjugatingWeight_pos a R x
  have hDiff := ((conjugatingWeight_contDiff a R).differentiable (by simp) x).hasFDerivAt
  have h := hDiff.pow 2
  change HasFDerivAt (fun y => (w y)^2) _ x at h
  have hId : directional d (fun y => (w y)^2) x = 2*(w x)^2*⟪g,d⟫_ℝ := by
    rw [directional,h.fderiv]
    simp only [show (2:ℕ)-1 = 1 by decide,pow_one,smul_apply,nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul]
    rw [conjugatingWeight_fderiv_apply]
    dsimp only [w,g]
    ring
  change ‖directional d (fun y => (w y)^2) x‖ ≤ _
  rw [hId,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
  calc
    _ ≤ (2*(w x)^2)*(‖g‖*‖d‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm g d) (by positivity)
    _ ≤ (2*(w x)^2)*((|a|/(2*R))*‖d‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (conjugatingWeight_log_gradient_bounds a hR x).1 (norm_nonneg _))
      (by positivity)
    _ = _ := by field_simp [hR.ne'] <;> ring

theorem conjugatingWeight_le_of_displacement {a R D : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    {x y : Space} (hD : ‖x-y‖ ≤ D) :
    conjugatingWeight a R x ≤ (1+D/R)^a*conjugatingWeight a R y := by
  let v : ℝ := ‖x‖/R
  let b : ℝ := ‖y‖/R
  let d : ℝ := D/R
  have hv : 0 ≤ v := div_nonneg (norm_nonneg _) hR.le
  have hb : 0 ≤ b := div_nonneg (norm_nonneg _) hR.le
  have hd : 0 ≤ d := div_nonneg ((norm_nonneg _).trans hD) hR.le
  have hxy : v ≤ b+d := by
    dsimp only [v,b,d]
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hR.le
    have h := norm_add_le y (x-y)
    rw [show y+(x-y) = x by abel] at h
    exact h.trans (add_le_add le_rfl hD)
  have hS : 1+v^2 ≤ (1+b^2)*(1+d)^2 := by
    have hq : b ≤ 1+b^2 := by nlinarith only [sq_nonneg (b-(1/2:ℝ))]
    calc
      _ ≤ 1+(b+d)^2 := add_le_add le_rfl (pow_le_pow_left₀ hv hxy 2)
      _ ≤ _ := by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hq),mul_nonneg (sq_nonneg b) (sq_nonneg d)]
  have hW : conjugatingWeight a R x = (1+v^2)^(a/2) :=
    congrArg (fun c : ℝ => (1+c)^(a/2:ℝ)) (div_pow ‖x‖ R 2).symm
  have hW' : conjugatingWeight a R y = (1+b^2)^(a/2) :=
    congrArg (fun c : ℝ => (1+c)^(a/2:ℝ)) (div_pow ‖y‖ R 2).symm
  rw [hW,hW']
  calc
    _ ≤ ((1+b^2)*(1+d)^2)^(a/2) := Real.rpow_le_rpow (by positivity) hS (div_nonneg ha (by norm_num))
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 1+b^2) (sq_nonneg _),
        ← Real.rpow_natCast_mul (show 0 ≤ 1+d by positivity)]
      norm_num
      rw [show 2*(a/2) = a by ring]
      exact mul_comm _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eLpNorm_density_sq {w : Space → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    {f : Space → E} (hf : Continuous f) :
    eLpNorm f 2 (densityMeasure fun x => (w x)^2) =
      eLpNorm (fun x => w x • f x) 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_two]
  congr 1
  unfold densityMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.measurable.pow_const 2).ennreal_ofReal
    (hf.enorm.measurable.pow_const 2)]
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply, ← ofReal_norm (w x • f x), norm_smul, Real.norm_of_nonneg (hw₀ x),
    ENNReal.ofReal_mul (hw₀ x),mul_pow,← ENNReal.ofReal_pow (hw₀ x), ofReal_norm]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem conjugatingWeight_coordinateJet_interpolation {g : Space → F}
    (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
    {a R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hLow : lpNorm g ∞ (densityMeasure fun x => (conjugatingWeight a R x)^2) ≤ U)
    (hHigh : ∀ l : List (Fin 3), l.length ≤ m →
      lpNorm (Sobolev.coordinateJet g l) 2
        (densityMeasure fun x => (conjugatingWeight a R x)^2) ≤ V)
    {j : ℕ} (hj : j ≤ m) {l : List (Fin 3)} (hl : l.length ≤ j) :
    lpNorm (Sobolev.coordinateJet g l) (Sobolev.spatialInterpolationExponent m j)
        (densityMeasure fun x => (conjugatingWeight a R x)^2) ≤
      (2*(m:ℝ)+|a|/R)^((j:ℝ)*((m:ℝ)-j)/2)*U^(1-(j:ℝ)/m)*V^((j:ℝ)/m) := by
  apply Sobolev.weighted_coordinateJet_interpolation hg hgK
    (((conjugatingWeight_contDiff a R).pow 2).of_le (by simp)) (fun _ => sq_nonneg _)
    (div_nonneg (abs_nonneg a) hR.le) _ hm hU hV hLow hHigh hj hl
  intro i x
  simpa only [show ‖axis i‖ = 1 by simp [axis,PiLp.norm_single],mul_one] using
    conjugatingWeight_sq_directional_le a hR (axis i) x

end ChaplyginBlowup.Acoustic
