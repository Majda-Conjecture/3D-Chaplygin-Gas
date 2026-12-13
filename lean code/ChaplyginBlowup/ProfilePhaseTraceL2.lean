import ChaplyginBlowup.ProfileAngularPrimitive
import ChaplyginBlowup.RadialEnvelope
import ChaplyginBlowup.OpenAIGeometry.IntervalTrace

/-! Restriction to the physical phase graph costs one angular derivative.
The proof uses the actual spatially weighted product measure and applies
to every measurable phase, including the transported fast phase. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Interval

namespace ChaplyginBlowup.Angle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem norm_sq_periodic_le_angularEnergy {p : ℝ} (hp : 0 < p)
    {f f' : ℝ → E} (hP : Function.Periodic f p)
    (hF : ∀ θ, HasDerivAt f (f' θ) θ) (hD : Continuous f') (θ : ℝ) :
    ‖f θ‖^2 ≤ (2/p)*(∫ s in 0..p, ‖f s‖^2) + (2*p)*(∫ s in 0..p, ‖f' s‖^2) := by
  obtain ⟨y,hy,he⟩ := hP.exists_mem_Ioc hp θ 0
  rw [zero_add] at hy
  rw [he]
  simpa only [sub_zero] using EulerIntervalTrace.pointwise_H1_trace f f' 0 p hp hD.continuousOn
    (fun s _ => hF s) y (Ioc_subset_Icc_self hy)

set_option maxHeartbeats 8000000 in
theorem phaseGraph_weighted_l2_sq_le [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ} (hp : 0 < p) (weight angle : X → ℝ)
    {F DF : X × ℝ → E} (hweight : Measurable weight) (hF : Measurable F) (hDF : Measurable DF)
    (hP : ∀ x, Function.Periodic (fun s => F (x,s)) p)
    (hθ : ∀ x s, HasDerivAt (fun r => F (x,r)) (DF (x,s)) s)
    (hC : ∀ x, Continuous (fun s => DF (x,s))) :
    let ν := volume.restrict (Ioc (0:ℝ) p)
    let U (z : X × ℝ) := weight z.1 • F z
    let V (z : X × ℝ) := weight z.1 • DF z
    (eLpNorm (fun x => U (x,angle x)) 2 μ)^2 ≤
      ENNReal.ofReal (2/p)*(eLpNorm U 2 (μ.prod ν))^2+ENNReal.ofReal (2*p)*(eLpNorm V 2 (μ.prod ν))^2 := by
  intro ν U V
  let A (z : X × ℝ) := ‖U z‖ₑ^2
  let B (z : X × ℝ) := ‖V z‖ₑ^2
  have hA : Measurable A := ((hweight.comp measurable_fst).smul hF).enorm.pow_const _
  have hB : Measurable B := ((hweight.comp measurable_fst).smul hDF).enorm.pow_const _
  have hSlice (x : X) : ‖U (x,angle x)‖ₑ^2 ≤
      ENNReal.ofReal (2/p)*(∫⁻ s, A (x,s) ∂ν)+ENNReal.ofReal (2*p)*(∫⁻ s, B (x,s) ∂ν) := by
    have h := norm_sq_periodic_le_angularEnergy hp
      (fun s => congrArg (weight x • ·) (hP x s))
      (fun s => (hθ x s).const_smul (weight x)) ((hC x).const_smul (weight x)) (angle x)
    have hf : Continuous (fun s => U (x,s)) := continuous_iff_continuousAt.mpr fun s =>
      ((hθ x s).const_smul (weight x)).continuousAt
    have hd : Continuous (fun s => V (x,s)) := (hC x).const_smul (weight x)
    have hOfReal {W : ℝ → E} (hW : Continuous W) :
        ENNReal.ofReal (∫ s in 0..p, ‖W s‖^2) = ∫⁻ s, ‖W s‖ₑ^2 ∂ν := by
      have hi : Integrable (fun s => ‖W s‖^2) ν := ((hW.norm.pow 2).intervalIntegrable 0 p).1
      rw [intervalIntegral.integral_of_le hp.le]
      change ENNReal.ofReal (∫ s, ‖W s‖^2 ∂ν) = _
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s => sq_nonneg _)]
      simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    have h₀ := ENNReal.ofReal_le_ofReal h
    change ENNReal.ofReal (‖U (x,angle x)‖^2) ≤
      ENNReal.ofReal ((2/p)*(∫ s in 0..p, ‖U (x,s)‖^2)+(2*p)*(∫ s in 0..p, ‖V (x,s)‖^2)) at h₀
    have hNonneg : 0 ≤ (2/p)*(∫ s in 0..p, ‖U (x,s)‖^2) :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hp.le fun _ _ => sq_nonneg _)
    have hVNonneg : 0 ≤ (2*p)*(∫ s in 0..p, ‖V (x,s)‖^2) :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hp.le fun _ _ => sq_nonneg _)
    rwa [ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm,ENNReal.ofReal_add hNonneg hVNonneg,
      ENNReal.ofReal_mul (show 0 ≤ 2/p by positivity),ENNReal.ofReal_mul (show 0 ≤ 2*p by positivity),
      hOfReal hf,hOfReal hd] at h₀
  rw [Dyadic.l2_square_integral,Dyadic.l2_square_integral,Dyadic.l2_square_integral]
  have hAm := (hA.lintegral_prod_right' (ν := ν)).const_mul (ENNReal.ofReal (2/p))
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (2/p)*(∫⁻ s, A (x,s) ∂ν)+ENNReal.ofReal (2*p)*(∫⁻ s, B (x,s) ∂ν) ∂μ :=
      lintegral_mono hSlice
    _ = _ := by
      rw [lintegral_add_left hAm,lintegral_const_mul _ (hA.lintegral_prod_right' (ν := ν)),
        lintegral_const_mul _ (hB.lintegral_prod_right' (ν := ν)),
        ← lintegral_prod A hA.aemeasurable,← lintegral_prod B hB.aemeasurable]

set_option maxHeartbeats 6800000 in
theorem phaseGraph_weighted_phaseJet_l2_sq_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (m : ℕ) [MeasurableSpace ((X × ℝ) [×m]→L[ℝ] E)] [BorelSpace ((X × ℝ) [×m]→L[ℝ] E)]
    [SecondCountableTopology ((X × ℝ) [×m]→L[ℝ] E)]
    (μ : Measure X) {p : ℝ} (hp : 0 < p)
    (weight angle : X → ℝ) (hw : Measurable weight)
    {F : X × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hP : ∀ x, Function.Periodic (fun s => F (x,s)) p) :
    let ν := μ.prod (volume.restrict (Ioc (0:ℝ) p))
    let U (z : X × ℝ) := weight z.1 • iteratedFDeriv ℝ m F z
    let V (z : X × ℝ) := weight z.1 • iteratedFDeriv ℝ (m+1) F z
    (eLpNorm (fun x => U (x,angle x)) 2 μ)^2 ≤
      ENNReal.ofReal (2/p)*(eLpNorm U 2 ν)^2+ENNReal.ofReal (2*p)*(eLpNorm V 2 ν)^2 := by
  intro ν U V
  let J := iteratedFDeriv ℝ m F
  let DJ (z : X × ℝ) := fderiv ℝ J z (0,1)
  have hm : (1:WithTop ℕ∞)+(m:WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [add_comm,← Nat.cast_succ]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl (m+1)
  have hJ : ContDiff ℝ 1 J := hF.iteratedFDeriv_right (m := 1) (i := m) hm
  have hDJ : Continuous DJ := (hJ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hShift : (fun z : X × ℝ => F (z+(0,p))) = F := by
    funext z
    rcases z with ⟨x,s⟩
    simpa only [Prod.mk_add_mk,add_zero] using hP x s
  have hJp (x : X) : Function.Periodic (fun s => J (x,s)) p := by
    intro s
    have h := congrArg (fun G => iteratedFDeriv ℝ m G (x,s)) hShift
    rw [iteratedFDeriv_comp_add_right] at h
    simpa only [Prod.mk_add_mk,add_zero,J] using h
  have hD (x : X) (s : ℝ) : HasDerivAt (fun r => J (x,r)) (DJ (x,s)) s := by
    have h := ((hJ.differentiable one_ne_zero (x,s)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x s)).hasDerivAt
    exact h
  have hG := phaseGraph_weighted_l2_sq_le μ hp weight angle hw hJ.continuous.measurable
    hDJ.measurable hJp hD (fun x => hDJ.comp (continuous_const.prodMk continuous_id))
  have hNorm (z : X × ℝ) : ‖DJ z‖ ≤ ‖iteratedFDeriv ℝ (m+1) F z‖ := by
    simpa only [DJ,J,norm_fderiv_iteratedFDeriv,Prod.norm_def,norm_zero,norm_one,
      max_eq_right (by norm_num : (0:ℝ) ≤ 1),mul_one] using
      (fderiv ℝ J z).le_opNorm ((0,1) : X × ℝ)
  have hDom : eLpNorm (fun z : X × ℝ => weight z.1 • DJ z) 2 ν ≤ eLpNorm V 2 ν :=
    eLpNorm_mono_ae (Eventually.of_forall fun z => by
      change ‖weight z.1 • DJ z‖ ≤ ‖weight z.1 • iteratedFDeriv ℝ (m+1) F z‖
      rw [norm_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left (hNorm z) (norm_nonneg _))
  refine hG.trans (add_le_add le_rfl ?_)
  exact mul_le_mul' le_rfl (pow_le_pow_left' hDom 2)

theorem phaseGraph_weighted_phaseJet_l2_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (m : ℕ) [MeasurableSpace ((X × ℝ) [×m]→L[ℝ] E)] [BorelSpace ((X × ℝ) [×m]→L[ℝ] E)]
    [SecondCountableTopology ((X × ℝ) [×m]→L[ℝ] E)]
    (μ : Measure X) {p : ℝ} (hp : 0 < p)
    (weight angle : X → ℝ) (hw : Measurable weight)
    {F : X × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hP : ∀ x, Function.Periodic (fun s => F (x,s)) p) {B : ℝ} (hB : 0 ≤ B) :
    let ν := μ.prod (volume.restrict (Ioc (0:ℝ) p))
    let U (z : X × ℝ) := weight z.1 • iteratedFDeriv ℝ m F z
    let V (z : X × ℝ) := weight z.1 • iteratedFDeriv ℝ (m+1) F z
    eLpNorm U 2 ν ≤ ENNReal.ofReal B →
    eLpNorm V 2 ν ≤ ENNReal.ofReal B →
    eLpNorm (fun x => U (x,angle x)) 2 μ ≤ ENNReal.ofReal (Real.sqrt (2/p+2*p)*B) := by
  intro ν U V hU hV
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  have hα : 0 ≤ 2/p := by positivity
  have hβ : 0 ≤ 2*p := by positivity
  calc
    _ ≤ ENNReal.ofReal (2/p)*(eLpNorm U 2 ν)^2+ENNReal.ofReal (2*p)*(eLpNorm V 2 ν)^2 :=
      phaseGraph_weighted_phaseJet_l2_sq_le m μ hp weight angle hw hF hP
    _ ≤ ENNReal.ofReal (2/p)*(ENNReal.ofReal B)^2+ENNReal.ofReal (2*p)*(ENNReal.ofReal B)^2 :=
      add_le_add (mul_le_mul' le_rfl (pow_le_pow_left' hU 2)) (mul_le_mul' le_rfl (pow_le_pow_left' hV 2))
    _ = _ := by
      rw [← add_mul,← ENNReal.ofReal_add hα hβ,← ENNReal.ofReal_pow hB 2,
        ← ENNReal.ofReal_mul (add_nonneg hα hβ),
        ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) hB) 2,
        mul_pow,Real.sq_sqrt (add_nonneg hα hβ)]

end ChaplyginBlowup.Angle
