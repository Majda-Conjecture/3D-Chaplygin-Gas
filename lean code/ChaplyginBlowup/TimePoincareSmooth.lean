import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The sharp zero-endpoint time inequality, first for smooth paths
whose zero endpoints lie strictly inside the comparison interval. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Interval RealInnerProductSpace Topology

namespace ChaplyginBlowup

private theorem hasDerivAt_scaled_cot (k t : ℝ) (hs : Real.sin (k * t) ≠ 0) :
    HasDerivAt (fun s => k * Real.cos (k*s) / Real.sin (k*s))
      (-k^2 - (k * Real.cos (k*t) / Real.sin (k*t))^2) t := by
  have hd : HasDerivAt (fun s : ℝ => k*s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hc : HasDerivAt (fun s => k*Real.cos (k*s)) (k*((-Real.sin (k*t))*k)) t :=
    ((Real.hasDerivAt_cos (k*t)).comp t hd).const_mul k
  have hsin : HasDerivAt (fun s => Real.sin (k*s)) (Real.cos (k*t)*k) t :=
    (Real.hasDerivAt_sin (k*t)).comp t hd
  let s := Real.sin (k*t)
  let c := Real.cos (k*t)
  have hq : HasDerivAt (fun r => k*Real.cos (k*r)/Real.sin (k*r))
      ((k*((-s)*k)*s-(k*c)*(c*k))/s^2) t := hc.fun_div hsin hs
  have he : (k*((-s)*k)*s-(k*c)*(c*k))/s^2 = -k^2-(k*c/s)^2 := by
    have hs' : s ≠ 0 := hs
    field_simp [hs']
  rwa [he] at hq

theorem time_poincare_smooth_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T)
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hfa : f a = 0) (hfb : f b = 0) :
    (∫ t in a..b, ‖f t‖^2) ≤ (T/Real.pi)^2 * (∫ t in a..b, ‖deriv f t‖^2) := by
  let k := Real.pi/T
  have hT : 0 < T := ha.trans (hab.trans_lt hb)
  have hk : 0 < k := div_pos Real.pi_pos hT
  let cot (t : ℝ) := k*Real.cos (k*t)/Real.sin (k*t)
  let primitive (t : ℝ) := cot t * ‖f t‖^2
  let d (t : ℝ) := (-k^2-cot t^2)*‖f t‖^2 + cot t*(2*⟪f t,deriv f t⟫)
  have hcot (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt cot (-k^2-cot t^2) t := by
    refine hasDerivAt_scaled_cot k t (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos hk (ha.trans_le ht.1)) ?_).ne'
    calc
      k*t = (Real.pi*t)/T := by dsimp only [k]; ring
      _ < Real.pi := (div_lt_iff₀ hT).mpr
        (mul_lt_mul_of_pos_left (ht.2.trans_lt hb) Real.pi_pos)
  have hDf (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hf.differentiable (by norm_num) t).hasDerivAt
  have hPrimitive (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt primitive (d t) t := by
    exact (hcot t ht).mul (hDf t).norm_sq
  have hcotC : ContinuousOn cot (Icc a b) :=
    fun t ht => (hcot t ht).continuousAt.continuousWithinAt
  have hDfc := hf.continuous_deriv_one
  have hfc := hf.continuous
  have hdc : ContinuousOn d (Icc a b) := by
    refine ((continuousOn_const.sub (hcotC.pow 2)).mul (hfc.norm.pow 2).continuousOn).add ?_
    exact hcotC.mul ((continuous_const.mul (hfc.inner hDfc)).continuousOn)
  have hdI := hdc.intervalIntegrable_of_Icc (μ := volume) hab
  have hIC : (∫ t in a..b, d t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hPrimitive t (uIcc_of_le hab ▸ ht)) hdI]
    simp [primitive,hfa,hfb]
  have hIdentity (t : ℝ) :
      ‖deriv f t - cot t • f t‖^2 = ‖deriv f t‖^2-k^2*‖f t‖^2-d t := by
    have hi : ⟪deriv f t,f t⟫ = ⟪f t,deriv f t⟫ := real_inner_comm _ _
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_right,hi]
    dsimp only [d]
    ring
  have hA : IntervalIntegrable (fun t => ‖deriv f t‖^2) volume a b :=
    (hDfc.norm.pow 2).intervalIntegrable a b
  have hB : IntervalIntegrable (fun t => k^2*‖f t‖^2) volume a b :=
    (continuous_const.mul (hfc.norm.pow 2)).intervalIntegrable a b
  have hNonneg := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab
    (f := fun t => ‖deriv f t - cot t • f t‖^2) (fun t => sq_nonneg _)
  have hCompare : k^2 * (∫ t in a..b, ‖f t‖^2) ≤ ∫ t in a..b, ‖deriv f t‖^2 := by
    simp_rw [hIdentity] at hNonneg
    rw [intervalIntegral.integral_sub (hA.sub hB) hdI,
      intervalIntegral.integral_sub hA hB, intervalIntegral.integral_const_mul, hIC, sub_zero] at hNonneg
    exact sub_nonneg.mp hNonneg
  have hprod : (T/Real.pi)^2 * k^2 = 1 := by
    dsimp only [k]
    field_simp [hT.ne', Real.pi_ne_zero]
  have h := mul_le_mul_of_nonneg_left hCompare (sq_nonneg (T/Real.pi))
  rwa [← mul_assoc, hprod, one_mul] at h

/-- The exact constant for smooth paths supported in an interior interval. -/
theorem time_poincare_smooth_supported {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T)
    {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hzero : ∀ t, t ≤ a ∨ b ≤ t → f t = 0) :
    (∫ t in 0..T, ‖f t‖^2) ≤ (T/Real.pi)^2 * (∫ t in 0..T, ‖deriv f t‖^2) := by
  have outer_integrals (g : ℝ → ℝ) (hg : Continuous g)
      (hz : ∀ t, t < a ∨ b < t → g t = 0) :
      (∫ t in 0..T, g t) = ∫ t in a..b, g t := by
    have hleft : (∫ t in 0..a, g t) = 0 := by
      apply intervalIntegral.integral_zero_ae
      rw [uIoc_of_le ha.le]
      filter_upwards [Measure.ae_ne volume a] with t hta ht
      exact hz t (Or.inl (lt_of_le_of_ne ht.2 hta))
    have hright : (∫ t in b..T, g t) = 0 := by
      apply intervalIntegral.integral_zero_ae
      rw [uIoc_of_le hb.le]
      exact Eventually.of_forall fun t ht => hz t (Or.inr ht.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 b) (hg.intervalIntegrable b T),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a b), hleft, hright, zero_add, add_zero]
  have hd (t : ℝ) (ht : t < a ∨ b < t) : deriv f t = 0 := by
    have he : f =ᶠ[𝓝 t] (fun _ => (0 : E)) := by
      rcases ht with ht | ht
      · exact mem_of_superset (Iio_mem_nhds ht) (fun s hs => hzero s (Or.inl (show s < a from hs).le))
      · exact mem_of_superset (Ioi_mem_nhds ht) (fun s hs => hzero s (Or.inr (show b < s from hs).le))
    simpa using he.deriv_eq
  rw [outer_integrals (fun t => ‖f t‖^2) (hf.continuous.norm.pow 2) (fun t h => by
      rw [hzero t (h.imp le_of_lt le_of_lt), norm_zero]; norm_num),
    outer_integrals (fun t => ‖deriv f t‖^2) (hf.continuous_deriv_one.norm.pow 2) (fun t h => by
      rw [hd t h, norm_zero]; norm_num)]
  exact time_poincare_smooth_interior ha hab hb hf (hzero a (Or.inl le_rfl)) (hzero b (Or.inr le_rfl))

private theorem sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, g t)^2 ≤ (b-a)*(∫ t in a..b, (g t)^2) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let A := ∫ t in a..b, g t
  let B := ∫ t in a..b, (g t)^2
  let c := A/(b-a)
  have hc : (b-a)*c = A := by
    dsimp only [c]
    field_simp
  have hExp (t : ℝ) : (g t-c)^2 = (g t)^2 - (2*c)*g t + c^2 := by ring
  have hSq := intervalIntegral.integral_nonneg_of_forall (μ := volume) hlt.le
    (f := fun t => (g t-c)^2) (fun _ => sq_nonneg _)
  have hq : IntervalIntegrable (fun t => (g t)^2) volume a b := (hg.pow 2).intervalIntegrable a b
  have hg' : IntervalIntegrable (fun t => (2*c)*g t) volume a b :=
    (continuous_const.mul hg).intervalIntegrable a b
  simp_rw [hExp] at hSq
  rw [intervalIntegral.integral_add (hq.sub hg') intervalIntegrable_const, intervalIntegral.integral_sub hq hg',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hSq
  change 0 ≤ B - (2*c)*A + (b-a)*c^2 at hSq
  have hn := mul_nonneg (sub_nonneg.mpr hlt.le) hSq
  have he : (b-a)*(B - (2*c)*A + (b-a)*c^2) = (b-a)*B - A^2 := by
    calc
      _ = (b-a)*B - 2*((b-a)*c)*A + ((b-a)*c)^2 := by ring
      _ = _ := by rw [hc]; ring
  rw [he] at hn
  exact sub_nonneg.mp hn

/-- Square of the modulus of continuity supplied by the L² derivative. -/
theorem time_trace_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) :
    ‖f b-f a‖^2 ≤ (b-a)*(∫ t in a..b, ‖deriv f t‖^2) := by
  have hD := hf.continuous_deriv_one
  have hFTC : (∫ t in a..b, deriv f t) = f b-f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hf.differentiable (by norm_num) t).hasDerivAt) (hD.intervalIntegrable a b)
  rw [← hFTC]
  have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := deriv f) hab
  have hpos := (norm_nonneg _).trans hle
  exact ((sq_le_sq₀ (norm_nonneg _) hpos).mpr hle).trans (sq_intervalIntegral_le hD.norm hab)

/-- The single-zero-endpoint estimate with the manuscript's constant. -/
theorem time_poincare_smooth_one_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E} (hf : ContDiff ℝ 1 f) (h0 : f 0 = 0) :
    (∫ t in 0..T, ‖f t‖^2) ≤ T^2/2 * (∫ t in 0..T, ‖deriv f t‖^2) := by
  let B := ∫ s in 0..T, ‖deriv f s‖^2
  have hD : IntervalIntegrable (fun t => ‖deriv f t‖^2) volume 0 T :=
    (hf.continuous_deriv_one.norm.pow 2).intervalIntegrable 0 T
  have hle (t : ℝ) (ht : t ∈ Icc 0 T) : ‖f t‖^2 ≤ t*B := by
    have ht0 : 0 ≤ t := ht.1
    have hs := time_trace_smooth ht0 hf
    rw [h0,sub_zero,sub_zero] at hs
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ ht0)
    exact intervalIntegral.integral_mono_interval le_rfl ht0 ht.2
      (Eventually.of_forall fun _ => sq_nonneg _) hD
  have hm : (∫ t in 0..T, ‖f t‖^2) ≤ ∫ t in 0..T, t*B := intervalIntegral.integral_mono_on hT
    ((hf.continuous.norm.pow 2).intervalIntegrable 0 T)
    ((continuous_id'.mul continuous_const : Continuous fun t : ℝ => t*B).intervalIntegrable 0 T) hle
  rwa [intervalIntegral.integral_mul_const, integral_id, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at hm

end ChaplyginBlowup
