import ChaplyginBlowup.TimePrimitiveGraph
import ChaplyginBlowup.TimeWeakDerivativeZero
import ChaplyginBlowup.L2OperatorField
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Weak derivatives in the genuine Bochner (H¹) graph space. -/

noncomputable section

open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Distributions ENNReal Interval

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem continuous_weighted_time_integral {T : ℝ} {a : ℝ → ℝ}
    (ha : Continuous a) (has : HasCompactSupport a) :
    Continuous (fun u : TimeL2 T E => ∫ t, a t • u t ∂timeMeasure T) := by
  let _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure, Real.volume_Ioc]⟩
  let A (t : ℝ) : E →L[ℝ] E := a t • 1
  have hc : Continuous A := ha.smul continuous_const
  have hcs : HasCompactSupport A := has.smul_right
  have hm : MemLp A ∞ (timeMeasure T) := hc.memLp_of_hasCompactSupport hcs
  let M := operatorFieldOnL2 (timeMeasure T) (hm.toLp A)
  have heq : (fun u : TimeL2 T E => ∫ t, a t • u t ∂timeMeasure T) =
      (fun v : TimeL2 T E => ∫ t, v t ∂timeMeasure T) ∘ M := by
    funext u
    apply integral_congr_ae
    filter_upwards [operatorFieldOnL2_ae (timeMeasure T) (hm.toLp A) u, hm.coeFn_toLp] with x hx hA
    change a x • u x = M u x
    rw [hx, hA]
    simp [A, one_apply_eq_self]
  rw [heq]
  have h : Continuous (fun v : TimeL2 T E => ∫ t, v t ∂timeMeasure T) := by
    simpa only [Measure.restrict_univ] using (continuous_setIntegral_L2 (E := E) (timeMeasure T) univ)
  exact h.comp M.continuous

/-- The usual weak time test identity for the closed (H¹) graph. -/
theorem H1_weak_time_test {T : ℝ} (hT : 0 < T) {w : Graph T E}
    (hw : w ∈ H1 (E := E) T) (φ : 𝓓(timeInterior T, ℝ)) :
    (∫ t, deriv (φ : ℝ → ℝ) t • w.fst t ∂timeMeasure T) +
      (∫ t, φ t • w.snd t ∂timeMeasure T) = 0 := by
  have hφd := (φ.contDiff.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).continuous_deriv_one
  let J (x : Graph T E) : E :=
    (∫ t, deriv (φ : ℝ → ℝ) t • x.fst t ∂timeMeasure T) +
      (∫ t, φ t • x.snd t ∂timeMeasure T)
  have hc : Continuous J :=
    ((continuous_weighted_time_integral hφd φ.hasCompactSupport.deriv).comp
      (WithLp.fstL 2 ℝ (TimeL2 T E) (TimeL2 T E)).continuous).add
      ((continuous_weighted_time_integral φ.contDiff.continuous φ.hasCompactSupport).comp
        (WithLp.sndL 2 ℝ (TimeL2 T E) (TimeL2 T E)).continuous)
  have hclosed : IsClosed {x | J x = 0} := isClosed_eq hc continuous_const
  change w ∈ {x | J x = 0}
  apply closure_minimal _ hclosed hw
  rintro _ ⟨g, rfl⟩
  change J (smoothGraph T g) = 0
  unfold J
  have h1 : (∫ t, deriv (φ : ℝ → ℝ) t • (smoothGraph T g).fst t ∂timeMeasure T) =
      ∫ t, deriv (φ : ℝ → ℝ) t • (g : ℝ → E) t ∂timeMeasure T :=
    integral_congr_ae ((smoothGraph_fst_ae T g).mono fun _ ht => congrArg (_ • ·) ht)
  have h2 : (∫ t, φ t • (smoothGraph T g).snd t ∂timeMeasure T) =
      ∫ t, φ t • deriv (g : ℝ → E) t ∂timeMeasure T :=
    integral_congr_ae ((smoothGraph_snd_ae T g).mono fun _ ht => congrArg (_ • ·) ht)
  rw [h1, h2]
  have hc1 := hφd.smul (smoothPaths_contDiff g).continuous
  have hc2 := φ.contDiff.continuous.smul (smoothPaths_contDiff_one g).continuous_deriv_one
  have hi1 : Integrable (fun t => deriv (φ : ℝ → ℝ) t • (g : ℝ → E) t) (timeMeasure T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hc1.intervalIntegrable 0 T)
  have hi2 : Integrable (fun t => φ t • deriv (g : ℝ → E) t) (timeMeasure T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hc2.intervalIntegrable 0 T)
  rw [← integral_add hi1 hi2]
  change (∫ t in Ioc 0 T, deriv (φ : ℝ → ℝ) t • (g : ℝ → E) t + φ t • deriv (g : ℝ → E) t) = 0
  rw [← intervalIntegral.integral_of_le hT.le]
  have hDer (t : ℝ) : HasDerivAt (fun s => φ s • (g : ℝ → E) s)
      (deriv (φ : ℝ → ℝ) t • (g : ℝ → E) t + φ t • deriv (g : ℝ → E) t) t := by
    have hφ := (φ.contDiff.differentiable (by simp) t).hasDerivAt
    have hg := (smoothPaths_differentiable g t).hasDerivAt
    rw [add_comm]
    exact hφ.smul hg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDer t)
    ((hc1.add hc2).intervalIntegrable 0 T)]
  obtain ⟨a, b, ha, _, hb, hs⟩ := testPath_interior_support hT φ
  simp [hs 0 (Or.inl ha.le), hs T (Or.inr hb.le)]

/-- An actual (L²) path and candidate weak derivative give a member of the
Bochner (H¹) graph once the scalar time test identity holds. -/
theorem mem_H1_of_weak_time_test {T : ℝ} (hT : 0 < T) (u v : TimeL2 T E)
    (h : ∀ φ : 𝓓(timeInterior T, ℝ),
      (∫ t, deriv (φ : ℝ → ℝ) t • u t ∂timeMeasure T) +
        (∫ t, φ t • v t ∂timeMeasure T) = 0) :
    WithLp.toLp 2 (u, v) ∈ H1 (E := E) T := by
  let _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure, Real.volume_Ioc]⟩
  let W := primitiveGraph hT.le v
  have hW : W ∈ H1 (E := E) T := primitiveGraph_mem_H1 hT v
  have hv : W.snd = v := rfl
  have huI : Integrable (u : ℝ → E) (timeMeasure T) :=
    memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent (by norm_num))
  have hwI : Integrable (W.fst : ℝ → E) (timeMeasure T) :=
    memLp_one_iff_integrable.mp ((Lp.memLp W.fst).mono_exponent (by norm_num))
  let f (t : ℝ) := u t - W.fst t
  have hz (φ : 𝓓(timeInterior T, ℝ)) :
      ∫ t, deriv (φ : ℝ → ℝ) t • f t ∂timeMeasure T = 0 := by
    have hWtest := H1_weak_time_test hT hW φ
    rw [hv] at hWtest
    have he := add_right_cancel ((h φ).trans hWtest.symm)
    have hd := (φ.contDiff.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).continuous_deriv_one
    have hm : MemLp (deriv (φ : ℝ → ℝ)) ∞ (timeMeasure T) :=
      hd.memLp_of_hasCompactSupport φ.hasCompactSupport.deriv
    simp_rw [f, smul_sub]
    have hiu : Integrable (fun t => deriv (φ : ℝ → ℝ) t • u t) (timeMeasure T) :=
      huI.smul_of_top_right hm
    have hiw : Integrable (fun t => deriv (φ : ℝ → ℝ) t • W.fst t) (timeMeasure T) :=
      hwI.smul_of_top_right hm
    rw [integral_sub hiu hiw, he, sub_self]
  obtain ⟨c, hc⟩ := ae_eq_const_of_weak_time_derivative_zero hT (huI.sub hwI) hz
  let g : smoothPaths E := ⟨fun _ => c, by
    change ContDiff ℝ (∞ : ℕ∞ω) (fun _ : ℝ => c)
    exact contDiff_const⟩
  let C := smoothGraph T g
  have hcH : C ∈ H1 (E := E) T := Submodule.le_topologicalClosure _ ⟨g, rfl⟩
  have hfst : u = W.fst + C.fst := by
    apply Lp.ext
    filter_upwards [hc, Lp.coeFn_add W.fst C.fst, smoothGraph_fst_ae T g] with x hx hAdd hG
    change C.fst x = c at hG
    change u x - W.fst x = c at hx
    rw [hAdd]
    change u x = W.fst x + C.fst x
    rw [hG]
    exact (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)
  have hsnd : C.snd = 0 := by
    apply Lp.ext
    filter_upwards [smoothGraph_snd_ae T g, Lp.coeFn_zero (E := E) (p := 2) (μ := timeMeasure T)]
      with t ht h0
    change C.snd t = deriv (fun _ : ℝ => c) t at ht
    rw [ht, h0]
    simp
  have hpair : WithLp.toLp 2 (u, v) = W + C := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (TimeL2 T E) (TimeL2 T E)).injective
    apply Prod.ext
    · exact hfst
    · change v = W.snd + C.snd
      rw [hv, hsnd, add_zero]
  rw [hpair]
  exact (H1 T).add_mem hW hcH

end ChaplyginBlowup.TimeSobolev
