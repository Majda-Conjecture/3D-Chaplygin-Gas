import ChaplyginBlowup.TimeTestPrimitive
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The integration constant for a weak Bochner time derivative. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Distributions ENNReal

namespace ChaplyginBlowup.TimeSobolev

private theorem testIntegral_restrict_eq {T : ℝ} (φ : 𝓓(timeInterior T, ℝ)) :
    ∫ t, φ t ∂timeMeasure T = ∫ t, φ t := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  by_contra h
  have hts : t ∈ tsupport (φ : ℝ → ℝ) := subset_closure h
  exact ht (Ioo_subset_Ioc_self (φ.tsupport_subset hts))

private theorem exists_timeTest_integral_one {T : ℝ} (hT : 0 < T) :
    ∃ φ : 𝓓(timeInterior T, ℝ), ∫ t, φ t ∂timeMeasure T = 1 := by
  let b : ContDiffBump (T / 2 : ℝ) := ⟨T / 8, T / 4, by positivity, by linarith⟩
  have hs : tsupport (b.normed volume) ⊆ Ioo 0 T := by
    rw [b.tsupport_normed_eq]
    intro t ht
    have hb : |t - T / 2| ≤ T / 4 := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, b] using ht
    constructor <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]
  let φ : 𝓓(timeInterior T, ℝ) :=
    ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, hs⟩
  refine ⟨φ, ?_⟩
  rw [testIntegral_restrict_eq]
  exact b.integral_normed

/-- An integrable path with zero distributional time derivative
is equal a.e. on the slab to a constant. -/
theorem ae_eq_const_of_weak_time_derivative_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {f : ℝ → E} (hf : Integrable f (timeMeasure T))
    (hzero : ∀ φ : 𝓓(timeInterior T, ℝ),
      ∫ t, deriv (φ : ℝ → ℝ) t • f t ∂timeMeasure T = 0) :
    ∃ c : E, f =ᵐ[timeMeasure T] fun _ => c := by
  obtain ⟨b, hb⟩ := exists_timeTest_integral_one hT
  let c : E := ∫ t, b t • f t ∂timeMeasure T
  have testInt (φ : 𝓓(timeInterior T, ℝ)) :
      Integrable (φ : ℝ → ℝ) (timeMeasure T) :=
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).restrict
  have testMulInt (φ : 𝓓(timeInterior T, ℝ)) :
      Integrable (fun t => φ t • f t) (timeMeasure T) :=
    hf.smul_of_top_right (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
  have ht (φ : 𝓓(timeInterior T, ℝ)) :
      ∫ t, φ t • (f t - c) ∂timeMeasure T = 0 := by
    let m : ℝ := ∫ t, φ t ∂timeMeasure T
    let θ : 𝓓(timeInterior T, ℝ) := φ - m • b
    have hm₀ : ∫ t, θ t = 0 := by
      rw [← testIntegral_restrict_eq θ]
      change (∫ t, φ t - m * b t ∂timeMeasure T) = 0
      rw [integral_sub (testInt φ) ((testInt b).const_mul m), integral_const_mul, hb, mul_one]
      exact sub_self m
    obtain ⟨ψ, hψ⟩ := exists_test_deriv_of_integral_zero hT θ hm₀
    have hθ := hzero ψ
    simp only [hψ] at hθ
    have hθ' : (∫ t, φ t • f t ∂timeMeasure T) = m • c := by
      change (∫ t, (φ t - m * b t) • f t ∂timeMeasure T) = 0 at hθ
      simp_rw [sub_smul, mul_smul] at hθ
      have hm : Integrable (fun t => m • (b t • f t)) (timeMeasure T) :=
        Integrable.smul m (testMulInt b)
      have hmInt : (∫ t, m • (b t • f t) ∂timeMeasure T) = m • c :=
        integral_smul m _
      rw [integral_sub (testMulInt φ) hm, hmInt] at hθ
      exact sub_eq_zero.mp hθ
    simp_rw [smul_sub]
    rw [integral_sub (testMulInt φ) ((testInt φ).smul_const c),
      integral_smul_const, hθ']
    exact sub_self (m • c)
  have hfo : IntegrableOn f (Ioo 0 T) volume :=
    (show IntegrableOn f (Ioc 0 T) volume from hf).mono_set Ioo_subset_Ioc_self
  have hc : IntegrableOn (fun _ : ℝ => c) (Ioo 0 T) volume := by
    exact integrableOn_const (by simp [Real.volume_Ioo]) (by finiteness)
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo 0 T → f t - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hfo.sub hc).locallyIntegrableOn
    intro g hg hgc hs
    let φ : 𝓓(timeInterior T, ℝ) := ⟨g, hg, hgc, hs⟩
    have hz : ∀ x ∉ Ioc 0 T, g x • (f x - c) = 0 := by
      intro x hx
      have hgx : g x = 0 := by
        by_contra h
        exact hx (Ioo_subset_Ioc_self (hs (subset_closure h)))
      rw [hgx, zero_smul]
    change (∫ x, g x • (f x - c) ∂(volume : Measure ℝ)) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact ht φ
  refine ⟨c, ?_⟩
  change f =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 T)] fun _ => c
  rw [← restrict_Ioo_eq_restrict_Ioc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  exact hae.mono fun t h ht' => sub_eq_zero.mp (h ht')

end ChaplyginBlowup.TimeSobolev
