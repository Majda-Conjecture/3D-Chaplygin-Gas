import ChaplyginBlowup.SpatialWeakDerivative
import ChaplyginBlowup.ExteriorCutoff
import ChaplyginBlowup.HilbertL2Dominated
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! Compact smooth tests exhaust a Schwartz test in the L² norm of
both its value and its true first spatial derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff ENNReal Distributions SchwartzMap LineDeriv RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private theorem tests_tendsto_L2_of_eventual_equality
    (φ : ℕ → SpatialTest K) (f : 𝓢(Space,K)) {B : Space → ℝ}
    (hB : MemLp B 2 volume) (hn : ∀ n x, ‖φ n x-f x‖ ≤ B x)
    (he : ∀ x, ∀ᶠ n : ℕ in atTop, φ n x = f x) :
    Tendsto (fun n => spatialTestL2 (φ n)) atTop (𝓝 (f.toLp 2 volume)) := by
  let W (n : ℕ) := spatialTestL2 (φ n)-f.toLp 2 volume
  have hW (n : ℕ) : (W n : Space → K) =ᵐ[volume] fun x => φ n x-f x :=
    (Lp.coeFn_sub _ _).trans ((spatialTestL2_ae (φ n)).sub (f.coeFn_toLp 2 volume))
  have hbd (n : ℕ) : ∀ᵐ x ∂volume, ‖W n x‖^2 ≤ B x^2 := by
    filter_upwards [hW n] with x hx
    rw [hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (hn n x) 2
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => W n x) atTop (𝓝 (0:K)) := by
    filter_upwards [ae_all_iff.2 hW] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [he x] with n h
    rw [hx n,h,sub_self]
  have h := tendsto_hilbertL2_zero_of_dominated W (fun x => B x^2) hB.integrable_sq hbd hlim
  have hc : Tendsto (fun _ : ℕ => f.toLp 2 (volume : Measure Space)) atTop
      (𝓝 (f.toLp 2 (volume : Measure Space))) := tendsto_const_nhds
  simpa only [W,sub_add_cancel,zero_add] using h.add hc

set_option maxHeartbeats 8500000 in
theorem exists_compact_spatialTests_tendsto_schwartz (f : 𝓢(Space,K)) :
    ∃ φ : ℕ → SpatialTest K,
      Tendsto (fun n => spatialTestL2 (φ n)) atTop (𝓝 (f.toLp 2 volume)) ∧
      ∀ e : Space, Tendsto (fun n => spatialTestL2 (TestFunction.lineDerivCLM ℝ e (φ n)))
        atTop (𝓝 ((∂_{e} f).toLp 2 volume)) := by
  let R (n : ℕ) := (n:ℝ)+1
  have hR (n : ℕ) : 0 < R n := by dsimp only [R]; positivity
  let χ (n : ℕ) := Acoustic.outerCutoff (R n)
  let φ (n : ℕ) : SpatialTest K :=
    ⟨fun x => χ n x • f x, (Acoustic.outerCutoff_smooth (R n)).smul (f.smooth ⊤),
      (Acoustic.outerCutoff_compact (hR n)).smul_right, fun _ _ => trivial⟩
  have hχ (n : ℕ) (x : Space) : |χ n x-1| ≤ 1 := by
    have h := Acoustic.outerCutoff_range (R n) x
    exact abs_le.2 ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have he (x : Space) : ∀ᶠ n : ℕ in atTop, χ n x = 1 ∧ gradient (χ n) x = 0 :=
    Acoustic.outerCutoff_exhausts x
  refine ⟨φ,?_,?_⟩
  · apply tests_tendsto_L2_of_eventual_equality φ f (B := fun x => ‖f x‖) (f.memLp 2 volume).norm
    · intro n x
      change ‖χ n x • f x-f x‖ ≤ ‖f x‖
      rw [show χ n x • f x-f x = (χ n x-1) • f x by rw [sub_smul,one_smul],
        norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ n x)
    · intro x
      filter_upwards [he x] with n hn
      change χ n x • f x = f x
      rw [hn.1,one_smul]
  intro e
  let df : 𝓢(Space,K) := ∂_{e} f
  let dφ (n : ℕ) : SpatialTest K := TestFunction.lineDerivCLM ℝ e (φ n)
  obtain ⟨C,hC,hDeriv⟩ := Acoustic.outerCutoff_derivatives
  have hd (n : ℕ) (x : Space) : dφ n x = χ n x • df x+⟪gradient (χ n) x,e⟫_ℝ • f x := by
    change (TestFunction.lineDerivCLM (k := ⊤) ℝ e (φ n) : SpatialTest K) x = _
    have he' : (TestFunction.lineDerivCLM (k := ⊤) ℝ e (φ n) : SpatialTest K) x =
        lineDeriv ℝ (φ n : Space → K) x e :=
      TestFunction.lineDerivCLM_apply_of_le (by simp)
    rw [he',((φ n).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    change fderiv ℝ (χ n • (f : Space → K)) x e = _
    have hDiff : DifferentiableAt ℝ (χ n) x :=
      (Acoustic.outerCutoff_smooth (R n)).differentiable (by simp) x
    rw [(hDiff.hasFDerivAt.smul (f.hasFDerivAt x)).fderiv]
    simp only [smul_apply,add_apply,smulRight_apply,df,SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [← inner_gradient_left,add_comm]
  let B (x : Space) := ‖df x‖+(C*‖e‖)*‖f x‖
  have hB : MemLp B 2 volume := (df.memLp 2 volume).norm.add ((f.memLp 2 volume).norm.const_mul _)
  apply tests_tendsto_L2_of_eventual_equality dφ df hB
  · intro n x
    rw [hd,show χ n x • df x+⟪gradient (χ n) x,e⟫_ℝ • f x-df x =
      (χ n x-1) • df x+⟪gradient (χ n) x,e⟫_ℝ • f x by rw [sub_smul,one_smul]; abel]
    have hOne : 1 ≤ R n := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hG : ‖gradient (χ n) x‖ ≤ C :=
      (hDeriv (R n) (hR n) x).1.trans (div_le_self hC.le hOne)
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,B]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hχ n x))
      (mul_le_mul_of_nonneg_right
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _)))
        (norm_nonneg _))
  · intro x
    filter_upwards [he x] with n hn
    rw [hd,hn.1,hn.2,one_smul,inner_zero_left,zero_smul,add_zero]

end ChaplyginBlowup
