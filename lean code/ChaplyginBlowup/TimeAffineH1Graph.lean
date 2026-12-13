import ChaplyginBlowup.TimeSobolevTrace

/-! The actual affine endpoint lift used in the fixed-carrier history
comparison. Its derivative cost is the terminal norm divided by sqrt T. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The H¹ graph of the affine path from zero to the prescribed endpoint. -/
def affineH1 (T : ℝ) (x : E) : H1 (E := E) T :=
  smoothInH1 T ⟨fun t => (t/T) • x, by
    change ContDiff ℝ ∞ (fun t : ℝ => (t/T) • x)
    exact (contDiff_id.div_const T).smul contDiff_const⟩

theorem trace_affineH1 {T : ℝ} (hT : 0 < T) (x : E) (t : Icc (0:ℝ) T) :
    trace hT (affineH1 T x) t = ((t:ℝ)/T) • x := by
  simp only [affineH1,trace_smooth,smoothTrace_apply]

omit [CompleteSpace E] in
theorem affineH1_derivative_ae (T : ℝ) (x : E) :
    (((affineH1 T x : H1 (E := E) T) : Graph T E).snd : ℝ → E) =ᵐ[timeMeasure T]
      (fun _ => T⁻¹ • x) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => (s/T) • x) (T⁻¹ • x) t := by
    simpa only [one_div,id_eq] using ((hasDerivAt_id t).div_const T).smul_const x
  exact (smoothGraph_snd_ae T _).trans (Filter.Eventually.of_forall (fun t => (hd t).deriv))

omit [CompleteSpace E] in
theorem affineH1_derivative_norm_sq {T : ℝ} (hT : 0 < T) (x : E) :
    ‖((affineH1 T x : H1 (E := E) T) : Graph T E).snd‖^2 = ‖x‖^2/T := by
  rw [timeL2_norm_sq_of_ae hT.le (affineH1_derivative_ae T x)]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_of_pos hT,mul_pow]
  field_simp

omit [CompleteSpace E] in
theorem affineH1_derivative_norm {T : ℝ} (hT : 0 < T) (x : E) :
    ‖((affineH1 T x : H1 (E := E) T) : Graph T E).snd‖ = ‖x‖/Real.sqrt T := by
  apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [affineH1_derivative_norm_sq hT,div_pow,Real.sq_sqrt hT.le]

end ChaplyginBlowup.TimeSobolev
