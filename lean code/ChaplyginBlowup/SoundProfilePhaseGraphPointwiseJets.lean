import ChaplyginBlowup.SoundProfileHessian
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The finite phase evaluation uses exactly one frequency per spatial
derivative. This bound is pointwise for the true phase graph. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 6400000 in
theorem norm_phaseGraph_iteratedFDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {freq C D : ℝ} (hf : 1 ≤ freq) (hD : 0 ≤ D) {φ : Space → ℝ} {F : Space × ℝ → E}
    (hφ : ContDiff ℝ ∞ φ) (hF : ContDiff ℝ ∞ F) (x : Space) (m : ℕ)
    (hFj : ∀ i ≤ m, ‖iteratedFDeriv ℝ i F (x,freq*φ x)‖ ≤ C)
    (hφj : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i (fun y => (y,φ y)) x‖ ≤ D^i) :
    ‖iteratedFDeriv ℝ m (fun y => F (y,freq*φ y)) x‖ ≤ (m.factorial:ℝ)*C*(freq*D)^m := by
  let G (y : Space) := (y,φ y)
  let L : (Space × ℝ) →L[ℝ] (Space × ℝ) := (fst ℝ Space ℝ).prod (freq • snd ℝ Space ℝ)
  have hG : ContDiff ℝ ∞ G := contDiff_id.prodMk hφ
  have hf₀ := zero_le_one.trans hf
  have hL : ‖L‖ ≤ freq := by
    apply opNorm_le_bound _ hf₀
    intro z
    change ‖(z.1,freq*z.2)‖ ≤ freq*‖z‖
    refine norm_prod_le_iff.mpr ⟨(norm_fst_le z).trans ?_,?_⟩
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (norm_nonneg z)
    · rw [norm_mul,Real.norm_of_nonneg hf₀]
      exact mul_le_mul_of_nonneg_left (norm_snd_le z) hf₀
  have hiTop (i : ℕ) : (i : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl i
  have hDer (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) :
      ‖iteratedFDeriv ℝ i (L ∘ G) x‖ ≤ (freq*D)^i := by
    calc
      _ ≤ ‖L‖*‖iteratedFDeriv ℝ i G x‖ := L.norm_iteratedFDeriv_comp_left hG.contDiffAt (hiTop i)
      _ ≤ freq*D^i := mul_le_mul hL (hφj i hi him) (norm_nonneg _) hf₀
      _ ≤ freq^i*D^i := mul_le_mul_of_nonneg_right
        (by simpa only [pow_one] using pow_le_pow_right₀ hf hi) (pow_nonneg hD _)
      _ = _ := (mul_pow _ _ _).symm
  have h := norm_iteratedFDeriv_comp_le hF (L.contDiff.comp hG) (hiTop m) x
    (fun i hi => hFj i hi) hDer
  exact h

end ChaplyginBlowup.Acoustic
