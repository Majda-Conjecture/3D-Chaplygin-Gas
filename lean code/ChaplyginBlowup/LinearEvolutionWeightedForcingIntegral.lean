import ChaplyginBlowup.FlowTwoTimeDuhamel

/-! Keep the integral of the normalized force in the relative propagator
estimate, so that spatial norms can be taken before the time supremum. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped Interval
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0:ℝ) T,E →L[ℝ] E)}

set_option maxHeartbeats 4200000 in
theorem path_div_weight_le_integral_of_relative_propagator (U : Evolution T hT B)
    (f : Trace T E) (g : Trace T ℝ) (hg : ∀ t, 0 < g t) (a : ℝ → E)
    (ha : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt a (B t (a t)+f t) (Icc 0 T) (t:ℝ))
    (s t : Icc (0:ℝ) T) (hst : s ≤ t) {K : ℝ}
    (hProp : ∀ r : Icc (0:ℝ) T, s ≤ r → r ≤ t → ‖U.propagator t r‖ ≤ K*g t/g r) :
    ‖a t‖/g t ≤ K*(‖a s‖/g s+
      ∫ r in (s:ℝ)..(t:ℝ), ‖traceExtension hT f r‖/traceExtension hT g r) := by
  let Z (r : ℝ) := U.forward t (U.transformedForcing f r)
  let F (r : ℝ) := ‖traceExtension hT f r‖/traceExtension hT g r
  have hZ : Continuous Z := (U.forward t).continuous.comp (U.transformedForcing_continuous f)
  have hF : Continuous F :=
    ((f.continuous.comp continuous_projIcc).norm).div (g.continuous.comp continuous_projIcc)
      (fun r => (hg (projIcc 0 T hT r)).ne')
  have hs₀ : (s:ℝ) ≤ (t:ℝ) := hst
  have hPoint (r : ℝ) (hr : r ∈ Icc (s:ℝ) (t:ℝ)) : ‖Z r‖ ≤ (K*g t)*F r := by
    have hin : r ∈ Icc 0 T := ⟨s.property.1.trans hr.1,hr.2.trans t.property.2⟩
    let r₀ : Icc (0:ℝ) T := ⟨r,hin⟩
    have he : projIcc 0 T hT r = r₀ := projIcc_of_mem hT hin
    change ‖U.forward t (extendPath T hT U.backward r (f (projIcc 0 T hT r)))‖ ≤
      (K*g t)*(‖f (projIcc 0 T hT r)‖/g (projIcc 0 T hT r))
    simp only [extendPath,traceExtension,he]
    change ‖U.propagator t r₀ (f r₀)‖ ≤ (K*g t)*(‖f r₀‖/g r₀)
    calc
      _ ≤ (K*g t/g r₀)*‖f r₀‖ :=
        (U.propagator t r₀).le_of_opNorm_le (hProp r₀ hr.1 hr.2) _
      _ = _ := by rw [div_mul_eq_mul_div,mul_div_assoc]
  have hInt : ‖∫ r in (s:ℝ)..(t:ℝ), Z r‖ ≤ (K*g t)*(∫ r in (s:ℝ)..(t:ℝ), F r) := by
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.norm_integral_le_integral_norm hs₀).trans
      (intervalIntegral.integral_mono_on hs₀ (hZ.norm.intervalIntegrable _ _)
        ((continuous_const.mul hF).intervalIntegrable _ _) hPoint)
  have hInitial : ‖U.propagator t s (a s)‖ ≤ (K*g t)*(‖a s‖/g s) := by
    calc
      _ ≤ (K*g t/g s)*‖a s‖ := (U.propagator t s).le_of_opNorm_le (hProp s le_rfl hst) _
      _ = _ := by rw [div_mul_eq_mul_div,mul_div_assoc]
  apply (div_le_iff₀ (hg t)).mpr
  rw [U.path_duhamel_between f a ha s t]
  exact (norm_add_le _ _).trans ((add_le_add hInitial hInt).trans_eq (by ring))

end EulerLinearDuhamel.Evolution
