import ChaplyginBlowup.GevreyCutoff
import ChaplyginBlowup.GevreyTwo
import ChaplyginBlowup.OpenAIGeometry.GevreyComposition
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! The actual flat cutoff ratio used for the seed in the pinned
supplement. The reciprocal is estimated at the positive denominator. -/

noncomputable section

open Set Filter
open scoped ContDiff

namespace ChaplyginBlowup.Seed

/-- The denominator in the manuscript's scalar cutoff. -/
def cutoffDenominator (s : ℝ) : ℝ := expNegInvGlue (1-s)+expNegInvGlue s

/-- The manuscript's (H_{\mathrm{cut}}). -/
def seedCutoffStep (s : ℝ) : ℝ := expNegInvGlue (1-s)/cutoffDenominator s

theorem seedCutoffStep_eq_smoothTransition (s : ℝ) :
    seedCutoffStep s = Real.smoothTransition (1-s) := by
  rw [seedCutoffStep,cutoffDenominator,Real.smoothTransition,sub_sub_cancel]

theorem seedCutoffStep_one {s : ℝ} (hs : s ≤ 0) : seedCutoffStep s = 1 := by
  rw [seedCutoffStep_eq_smoothTransition]
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem seedCutoffStep_zero {s : ℝ} (hs : 1 ≤ s) : seedCutoffStep s = 0 := by
  rw [seedCutoffStep_eq_smoothTransition]
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

theorem seedCutoffStep_range (s : ℝ) : seedCutoffStep s ∈ Icc (0:ℝ) 1 := by
  rw [seedCutoffStep_eq_smoothTransition]
  exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem cutoffDenominator_lower (s : ℝ) : Real.exp (-2) ≤ cutoffDenominator s := by
  have h := show expNegInvGlue (1/2:ℝ) = Real.exp (-2) by norm_num [expNegInvGlue]
  rw [← h]
  rcases le_total (1/2:ℝ) s with h₁ | h₁
  · exact (expNegInvGlue.monotone h₁).trans (le_add_of_nonneg_left (expNegInvGlue.nonneg _))
  · exact (expNegInvGlue.monotone (show (1/2:ℝ) ≤ 1-s by linarith)).trans
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _))

private theorem cutoffFlat_gevrey : GevreyTwo expNegInvGlue := by
  refine ⟨expNegInvGlue.contDiff,1,16,by norm_num,by norm_num,?_⟩
  intro n s
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,one_mul]
  exact GevreyCutoff.expNegInvGlue_gevrey_bound n s

private theorem cutoffMirroredFlat_gevrey : GevreyTwo (fun s : ℝ => expNegInvGlue (1-s)) := by
  refine ⟨expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id),1,16,by norm_num,by norm_num,?_⟩
  intro n s
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,one_mul]
  simpa only [iteratedDeriv_comp_const_sub,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    using GevreyCutoff.expNegInvGlue_gevrey_bound n (1-s)

private theorem cutoffDenominator_gevrey : GevreyTwo cutoffDenominator := by
  have hf := cutoffMirroredFlat_gevrey.smooth
  have hg := cutoffFlat_gevrey.smooth
  refine ⟨hf.add hg,2,16,by norm_num,by norm_num,?_⟩
  intro n s
  change ‖iteratedFDeriv ℝ n (fun x : ℝ => expNegInvGlue (1-x)+expNegInvGlue x) s‖ ≤ _
  have hn : (n:WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  rw [fun_iteratedFDeriv_add_apply (hf.contDiffAt.of_le hn) (hg.contDiffAt.of_le hn)]
  have hF : ‖iteratedFDeriv ℝ n (fun t : ℝ => expNegInvGlue (1-t)) s‖ ≤
      (16:ℝ)^n*(n.factorial:ℝ)^2 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    simpa only [iteratedDeriv_comp_const_sub,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      using GevreyCutoff.expNegInvGlue_gevrey_bound n (1-s)
  have hG : ‖iteratedFDeriv ℝ n expNegInvGlue s‖ ≤ (16:ℝ)^n*(n.factorial:ℝ)^2 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact GevreyCutoff.expNegInvGlue_gevrey_bound n s
  exact (norm_add_le _ _).trans ((add_le_add hF hG).trans_eq (by ring))

private theorem cutoff_inverse_jet {y d : ℝ} (hd : 0 < d) (hy : d ≤ y) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (Inv.inv : ℝ → ℝ) y‖ ≤ d⁻¹*(d⁻¹)^n*(n.factorial:ℝ)^2 := by
  have hY := hd.trans_le hy
  have hF : (1:ℝ) ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hZ : (-1-(n:ℤ)) = -((n+1:ℕ):ℤ) := by omega
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,
    iter_deriv_inv,hZ,zpow_neg,zpow_natCast,← inv_pow]
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (inv_nonneg.mpr hY.le),abs_of_nonneg (show 0 ≤ (n.factorial:ℝ) from Nat.cast_nonneg _)]
  calc
    _ ≤ (n.factorial:ℝ)^2*(d⁻¹)^(n+1) := by
      have hn : (n.factorial:ℝ) ≤ (n.factorial:ℝ)^2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) hF
      exact mul_le_mul hn (pow_le_pow_left₀ (inv_nonneg.mpr hY.le) ((inv_le_inv₀ hY hd).mpr hy) _)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; ring

private theorem cutoffInverseDenominator_gevrey : GevreyTwo (fun s : ℝ => (cutoffDenominator s)⁻¹) := by
  let d := Real.exp (-2)
  have hd : 0 < d := Real.exp_pos _
  have hD : ∀ s, d ≤ cutoffDenominator s := cutoffDenominator_lower
  obtain ⟨A,R,hA,hR,hJet⟩ := cutoffDenominator_gevrey.estimates
  have hS := cutoffDenominator_gevrey.smooth
  refine ⟨hS.inv (fun x => (hd.trans_le (hD x)).ne'),d⁻¹,R*(A*d⁻¹+2),
    inv_nonneg.mpr hd.le,by positivity,?_⟩
  intro n s
  have hn : (n:WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  have hs : ContDiffAt ℝ n cutoffDenominator s := hS.contDiffAt.of_le hn
  have hi : ContDiffAt ℝ n (Inv.inv : ℝ → ℝ) (cutoffDenominator s) :=
    contDiffAt_id.inv (hd.trans_le (hD s)).ne'
  exact EulerGevreyComposition.norm_iteratedFDeriv_comp_gevrey_at cutoffDenominator (Inv.inv : ℝ → ℝ)
    n s hs hi d⁻¹ A R d⁻¹ (inv_nonneg.mpr hd.le) hA hR (inv_nonneg.mpr hd.le)
    (fun j _ => cutoff_inverse_jet hd (hD s) j) (fun j _ _ => hJet j s)

theorem seedCutoffStep_gevrey : GevreyTwo seedCutoffStep := by
  change GevreyTwo (fun s : ℝ => expNegInvGlue (1-s)/cutoffDenominator s)
  simpa only [div_eq_mul_inv] using cutoffMirroredFlat_gevrey.mul cutoffInverseDenominator_gevrey

end ChaplyginBlowup.Seed
