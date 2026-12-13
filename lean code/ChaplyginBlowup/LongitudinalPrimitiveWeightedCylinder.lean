import ChaplyginBlowup.ProfileAngularSmooth
import ChaplyginBlowup.ProfileAngularPrimitive
import ChaplyginBlowup.RadialEnvelope
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Proposition 5.3 uses a joint space-angle L² norm for the longitudinal
primitive. Integrate on each angular fibre before integrating in space.
The spatial multiplier is applied after differentiation of the fields. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Angle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem normalizedPrimitive_period_l2 {p : ℝ} (hp : 0 < p) {f : ℝ → E} (hf : Continuous f) :
    let σ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) p)
    eLpNorm (normalizedPrimitive p f) 2 σ ≤ ENNReal.ofReal (2*p)*eLpNorm f 2 σ := by
  intro σ
  let C := ∫ y in (0:ℝ)..p, ‖f y‖
  let F (θ : ℝ) := ∫ s in (0:ℝ)..θ, f s
  have raw {θ : ℝ} (hθ : θ ∈ Icc 0 p) : ‖F θ‖ ≤ C :=
    (intervalIntegral.norm_integral_le_integral_norm hθ.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hθ.1 hθ.2
        (Filter.Eventually.of_forall fun y => norm_nonneg (f y)) (hf.norm.intervalIntegrable _ _))
  have mean : ‖averageOf p F‖ ≤ C := by
    have est : ‖∫ s in (0:ℝ)..p, F s‖ ≤ C*|p-0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => by
        rw [uIoc_of_le hp.le] at hs
        exact raw ⟨hs.1.le,hs.2⟩)
    rw [sub_zero,abs_of_pos hp] at est
    rw [averageOf,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact (mul_le_mul_of_nonneg_left est (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)
  have pt : ∀ᵐ θ ∂σ, ‖normalizedPrimitive p f θ‖ ≤ 2*C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := p))] with θ hθ
    exact ((norm_sub_le (F θ) (averageOf p F)).trans (add_le_add (raw ⟨hθ.1.le,hθ.2⟩) mean)).trans_eq
      (two_mul C).symm
  have mass : σ univ=ENNReal.ofReal p := by simp [σ,Real.volume_Ioc]
  let a := (ENNReal.ofReal p)^(1/2:ℝ)
  have source : ENNReal.ofReal C=eLpNorm f 1 σ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    dsimp only [C,σ]
    rw [intervalIntegral.integral_of_le hp.le]
    exact ofReal_integral_norm_eq_lintegral_enorm (hf.intervalIntegrable 0 p).1
  have compare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := σ)
    (by norm_num : (1:ℝ≥0∞) ≤ 2) hf.aestronglyMeasurable
  have cauchy : ENNReal.ofReal C ≤ eLpNorm f 2 σ*a := by
    rw [source]
    simpa only [mass,show (1/(1:ℝ≥0∞).toReal-1/(2:ℝ≥0∞).toReal)=(1/2:ℝ) by norm_num,a] using compare
  have aa : a*a=ENNReal.ofReal p := by
    dsimp only [a]
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have bound := eLpNorm_le_of_ae_bound (p := 2) pt
  rw [mass,show (2:ℝ≥0∞).toReal⁻¹=(1/2:ℝ) by norm_num,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at bound
  calc
    _ ≤ a*(ENNReal.ofReal 2*ENNReal.ofReal C) := bound
    _ ≤ a*(ENNReal.ofReal 2*(eLpNorm f 2 σ*a)) :=
      mul_le_mul_right (mul_le_mul_right cauchy _) _
    _ = (ENNReal.ofReal 2*(a*a))*eLpNorm f 2 σ := by ac_rfl
    _ = _ := by rw [aa,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]

theorem weighted_normalizedPrimitive_cylinder_l2 {p : ℝ} (hp : 0 < p)
    (w : Space → ℝ) (hw : Continuous w) (F : Space × ℝ → E) (hf : ContDiff ℝ ∞ F) :
    let σ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) p)
    let ν := (volume : Measure Space).prod σ
    let G (y : Space × ℝ) := w y.1 • normalizedPrimitive p (fun θ => F (y.1,θ)) y.2
    let U (y : Space × ℝ) := w y.1 • F y
    eLpNorm G 2 ν ≤ ENNReal.ofReal (2*p)*eLpNorm U 2 ν ∧ (MemLp U 2 ν → MemLp G 2 ν) := by
  intro σ ν G U
  let k := ENNReal.ofReal (2*p)
  have sg : Continuous G := (hw.comp continuous_fst).smul (normalizedPrimitive_joint_contDiff hp.le hf).continuous
  have su : Continuous U := (hw.comp continuous_fst).smul hf.continuous
  have fibres (x : Space) : eLpNorm (fun θ => G (x,θ)) 2 σ ≤ k*eLpNorm (fun θ => U (x,θ)) 2 σ := by
    have commute : (fun θ => G (x,θ))=normalizedPrimitive p (fun θ => U (x,θ)) := by
      funext θ
      simp only [G,U,normalizedPrimitive,averageOf,intervalIntegral.integral_smul,smul_sub,
        smul_comm (w x) p⁻¹]
    rw [commute]
    exact normalizedPrimitive_period_l2 hp (su.comp (continuous_const.prodMk continuous_id))
  have fubini (A : Space × ℝ → E) (hA : Continuous A) :
      (eLpNorm A 2 ν)^2 = ∫⁻ x, (eLpNorm (fun θ => A (x,θ)) 2 σ)^2 := calc
    _ = ∫⁻ y, ‖A y‖ₑ^2 ∂ν := Dyadic.l2_square_integral A ν
    _ = ∫⁻ x, ∫⁻ θ, ‖A (x,θ)‖ₑ^2 ∂σ := lintegral_prod _ (hA.enorm.measurable.pow_const (2:ℕ)).aemeasurable
    _ = _ := lintegral_congr fun x => (Dyadic.l2_square_integral (fun θ => A (x,θ)) σ).symm
  have sq : (eLpNorm G 2 ν)^2 ≤ (k*eLpNorm U 2 ν)^2 := calc
    _ = _ := fubini G sg
    _ ≤ ∫⁻ x, k^2*(eLpNorm (fun θ => U (x,θ)) 2 σ)^2 :=
      lintegral_mono fun x => (ENNReal.pow_le_pow_left (n := 2) (fibres x)).trans_eq (mul_pow _ _ 2)
    _ = k^2*(eLpNorm U 2 ν)^2 := by
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),fubini U su]
    _ = _ := (mul_pow _ _ 2).symm
  have bound := (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp sq
  exact ⟨bound,fun mem => ⟨sg.aestronglyMeasurable,bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top mem.2)⟩⟩

end ChaplyginBlowup.Angle
