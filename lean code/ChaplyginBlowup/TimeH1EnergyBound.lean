import ChaplyginBlowup.TimeH1Energy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A one-sided energy bound for actual H¹ time paths with L² forcing. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

set_option maxHeartbeats 1300000 in
private theorem le_exp_of_integral_bound {T a L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ t ∈ Icc 0 T, f t ≤ a + ∫ s in 0..t, L * f s) :
    ∀ t ∈ Icc 0 T, f t ≤ Real.exp (L*t) * a := by
  let G (t : ℝ) := a + ∫ s in 0..t, L * f s
  let E (t : ℝ) := Real.exp (-(L*t))
  let H (t : ℝ) := E t * G t
  have hG (t : ℝ) : HasDerivAt G (L * f t) t := by
    have h : Continuous (fun s => L * f s) := continuous_const.mul hf
    exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
      (h.stronglyMeasurableAtFilter volume (𝓝 t)) h.continuousAt).const_add a
  have hE (t : ℝ) : HasDerivAt E (-L * E t) t := by
    have h : HasDerivAt (fun s : ℝ => -L * s) (-L) t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul (-L))
    have hh : HasDerivAt E (E t * -L) t := by
      simpa only [E,neg_mul] using h.exp
    exact (mul_comm (E t) (-L)) ▸ hh
  have hH (t : ℝ) : HasDerivAt H (E t * (L * (f t - G t))) t := by
    have ht : (-L * E t) * G t + E t * (L * f t) = E t * (L * (f t - G t)) := by ring
    exact ht ▸ (hE t).mul (hG t)
  have hM : AntitoneOn H (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s _ => (hH s).continuousAt.continuousWithinAt)
      (fun s _ => (hH s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hH s).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr (hb s (interior_subset hs)))))
  intro t ht
  have htA : H t ≤ H 0 := hM ⟨le_rfl,hT⟩ ht ht.1
  have hZero : H 0 = a := by simp [H,E,G]
  rw [hZero] at htA
  have hB : E t * f t ≤ a :=
    (mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le).trans htA
  have hcancel : Real.exp (L*t) * E t = 1 := by
    change Real.exp (L*t) * Real.exp (-(L*t)) = 1
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  simpa only [← mul_assoc,hcancel,one_mul] using
    mul_le_mul_of_nonneg_left hB (Real.exp_pos (L*t)).le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option maxHeartbeats 2600000 in
/-- Energy comparison on the graph itself. Its error can be measured in the
full time L² norm, uniformly for every terminal time in the same slab. -/
theorem trace_norm_sq_le_of_energy_growth {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (u : H1 (E := H) T) (e : TimeL2 T F)
    (h : ∀ᵐ s ∂timeMeasure T, 2 * ⟪(u : Graph T H).fst s,(u : Graph T H).snd s⟫ ≤
      L * ‖(u : Graph T H).fst s‖^2 + ‖e s‖^2) :
    ∀ t : Icc (0 : ℝ) T, ‖trace hT u t‖ ^ 2 ≤ Real.exp (L*(t : ℝ)) *
      (‖trace hT u (leftEndpoint hT.le)‖ ^ 2 + ‖e‖^2) := by
  let Y := traceExtension hT.le (trace hT u)
  let E (s : ℝ) := ‖Y s‖ ^ 2
  let a := ‖trace hT u (leftEndpoint hT.le)‖ ^ 2
  let μ := timeMeasure T
  have hY : Continuous Y := (trace hT u).continuous.comp continuous_projIcc
  have hE : Continuous E := hY.norm.pow 2
  have hIntE : Integrable (fun s => L * E s) μ := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
    exact (continuous_const.mul hE).intervalIntegrable 0 T
  have hIntD : Integrable (fun s => 2 * ⟪(u : Graph T H).fst s,(u : Graph T H).snd s⟫) μ :=
    (L2.integrable_inner (𝕜 := ℝ) (u : Graph T H).fst (u : Graph T H).snd).const_mul 2
  have heSq : Integrable (fun s => ‖e s‖^2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℝ) e e)
  have heInt : ∫ s, ‖e s‖^2 ∂μ = ‖e‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq,μ]
  have hBound (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ a + ‖e‖^2 + ∫ s in 0..t, L * E s := by
    let S := Ioc (0 : ℝ) t
    have hν : μ.restrict S = volume.restrict S :=
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2)
    have hAve : ∀ᵐ s ∂μ, 2 * ⟪(u : Graph T H).fst s,(u : Graph T H).snd s⟫ ≤ L * E s + ‖e s‖^2 := by
      filter_upwards [h,trace_ae_eq hT u] with s hs hu
      change 2 * ⟪(u : Graph T H).fst s,(u : Graph T H).snd s⟫ ≤ L * ‖Y s‖^2 + ‖e s‖^2
      change (u : Graph T H).fst s = Y s at hu
      rwa [← hu]
    have hMono := setIntegral_mono_ae hIntD.integrableOn (hIntE.add heSq).integrableOn hAve (s := S)
    have hSplit : (∫ s in S, ((fun r => L * E r) + fun r => ‖e r‖^2) s ∂μ) =
        (∫ s in S, L * E s ∂μ) + ∫ s in S, ‖e s‖^2 ∂μ :=
      integral_add hIntE.integrableOn heSq.integrableOn
    rw [hSplit] at hMono
    have hRange := trace_norm_sq_sub_eq_integral hT u ⟨t,ht⟩
    have htY : Y t = trace hT u ⟨t,ht⟩ := by
      change traceExtension hT.le (trace hT u) t = _
      rw [traceExtension,projIcc_of_mem _ ht]
    have heSub := setIntegral_le_integral (s := S) heSq
      (Eventually.of_forall fun s => sq_nonneg ‖e s‖)
    rw [heInt] at heSub
    rw [intervalIntegral.integral_of_le ht.1,← hν] at hRange
    have hTwice : (‖trace hT u ⟨t,ht⟩‖ ^ 2 -
        ‖trace hT u (leftEndpoint hT.le)‖ ^ 2) =
        ∫ s in S, 2 * ⟪(u : Graph T H).fst s,(u : Graph T H).snd s⟫ ∂μ := by
      rw [integral_const_mul]
      linarith only [hRange]
    rw [intervalIntegral.integral_of_le ht.1,← hν]
    change ‖Y t‖^2 ≤ a + ‖e‖^2 + ∫ s in S, L * E s ∂μ
    rw [htY]
    dsimp only [a]
    linarith only [hTwice,hMono,heSub]
  intro t
  have hDone := le_exp_of_integral_bound hT.le hL hE hBound t t.property
  have htY : Y t = trace hT u t := by
    change traceExtension hT.le (trace hT u) t = _
    rw [traceExtension,projIcc_of_mem _ t.property]
  simpa only [E,htY,a] using hDone

end ChaplyginBlowup.TimeSobolev
