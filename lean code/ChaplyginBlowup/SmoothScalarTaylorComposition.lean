import ChaplyginBlowup.SobolevScalarTaylorComposition
import ChaplyginBlowup.SmoothScalarSobolevApproximation
import ChaplyginBlowup.SobolevWeightedTransformLimit

/-! Pass Taylor's scalar composition estimate to the actual smooth
physical field, using strong L² convergence and real-order lower
semicontinuity. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff ENNReal SchwartzMap Topology

namespace ChaplyginBlowup.Sobolev

set_option maxHeartbeats 4200000 in
theorem exists_smoothScalarTaylorComposition_fourier_bound {s : ℝ} (m : ℕ)
    (hs : 0 < s) (hsm : s < (m:ℝ)) {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : ℝ → ℝ), ContDiff ℝ ∞ G → G 0 = 0 →
      (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ A) →
      (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (fderiv ℝ G) x‖ ≤ A) →
      ∀ (f : Space → ℝ), ContDiff ℝ ∞ f →
      (∀ j, MemLp (iteratedFDeriv ℝ j f) 2 (volume : Measure Space)) →
      (∀ x, ‖f x‖ ≤ B) →
      ∀ {u g : SpatialL2}, (u : Space → ℂ) =ᵐ[volume] (fun x => (f x : ℂ)) →
        IsWeightedTransform s u g →
      ∃ w h : SpatialL2, (w : Space → ℂ) =ᵐ[volume] (fun x => (G (f x) : ℂ)) ∧
        IsWeightedTransform s w h ∧ ‖h‖ ≤ C*‖g‖ := by
  obtain ⟨C,hC,composition⟩ := exists_scalarTaylorComposition_fourier_bound m hs hsm hB hA
  refine ⟨C,hC,?_⟩
  intro G hG hG₀ hGA hDG f hf hf₂ hfNorm u g hu hg
  obtain ⟨F,U,H,hF,hU,hH,limU,limH⟩ :=
    exists_compact_schwartz_approximants_at_real_order hf hf₂ hfNorm m hsm.le hu hg
  have atApprox (n : ℕ) :
      ∃ w h : SpatialL2, (w : Space → ℂ) =ᵐ[volume] (fun x => (G (F n x) : ℂ)) ∧
        IsWeightedTransform s w h ∧ ‖h‖ ≤ C*‖H n‖ := by
    let fC := (F n).postcompCLM Complex.ofRealCLM
    have same : fC.toLp 2 (volume : Measure Space) = U n :=
      Lp.ext ((fC.coeFn_toLp 2 volume).trans (hU n).symm)
    exact composition G hG hG₀ hGA hDG (F n) (hF n) (H n) (same.symm ▸ hH n)
  choose W J readW hJ hJBound using atApprox
  have hDiff (x : ℝ) : ‖fderiv ℝ G x‖ ≤ A := by
    simpa only [norm_iteratedFDeriv_zero] using hDG 0 (Nat.zero_le m) x
  have lip (x y : ℝ) : ‖G y-G x‖ ≤ A*‖y-x‖ :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => hG.differentiable (by simp) t) (fun t _ => hDiff t) (mem_univ x) (mem_univ y)
  have hfMem : MemLp f 2 (volume : Measure Space) := by
    apply (Complex.reCLM.comp_memLp' (Lp.memLp u)).ae_eq
    filter_upwards [hu] with x hx
    change (u x).re = f x
    rw [hx,Complex.ofReal_re]
  have hMem : MemLp (fun x => G (f x)) 2 (volume : Measure Space) :=
    hfMem.of_le_mul (hG.continuous.comp hf.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [hG₀,sub_zero] using lip 0 (f x))
  have hMemC : MemLp (fun x => (G (f x) : ℂ)) 2 (volume : Measure Space) :=
    Complex.ofRealCLM.comp_memLp' hMem
  let w : SpatialL2 := hMemC.toLp _
  have hw : (w : Space → ℂ) =ᵐ[volume] fun x => (G (f x) : ℂ) := hMemC.coeFn_toLp
  have hErr (n : ℕ) : ‖W n-w‖ ≤ A*‖U n-u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (W n) w,Lp.coeFn_sub (U n) u,readW n,hw,hU n,hu]
      with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,h₅,h₆,← Complex.ofReal_sub,← Complex.ofReal_sub,
      Complex.norm_real,Complex.norm_real]
    exact lip (f x) (F n x)
  have hTo : Tendsto W atTop (𝓝 w) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hUpper := (tendsto_iff_norm_sub_tendsto_zero.mp limU).const_mul A
    rw [mul_zero] at hUpper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun _ => norm_nonneg _) hErr
  have lower (δ : ℝ) (hδ : 0 < δ) :
      ∃ b : SpatialL2, IsWeightedTransform s w b ∧ ‖b‖ ≤ C*(‖g‖+δ) := by
    have cap : ∀ᶠ n in atTop, ‖J n‖ ≤ C*(‖g‖+δ) := by
      filter_upwards [limH.norm.eventually (Iio_mem_nhds (lt_add_of_pos_right ‖g‖ hδ))] with n hn
      exact (hJBound n).trans (mul_le_mul_of_nonneg_left hn.le hC)
    exact exists_weightedTransform_of_bounded_approximants
      (mul_nonneg hC (add_nonneg (norm_nonneg _) hδ.le)) hTo hJ cap
  obtain ⟨b,hb,_⟩ := lower 1 zero_lt_one
  refine ⟨w,b,hw,hb,le_of_forall_pos_le_add fun ε hε => ?_⟩
  let δ := ε/(C+1)
  have hδ : 0 < δ := div_pos hε (by linarith only [hC])
  obtain ⟨b',hb',hCap⟩ := lower δ hδ
  have same : b = b' := Lp.ext (hb.trans hb'.symm)
  have hCap' : C*δ ≤ ε := by
    have he : (C+1)*δ = ε := by dsimp only [δ]; field_simp
    nlinarith only [he,hδ.le]
  rw [same]
  exact hCap.trans (by rw [mul_add]; exact add_le_add le_rfl hCap')

end ChaplyginBlowup.Sobolev
