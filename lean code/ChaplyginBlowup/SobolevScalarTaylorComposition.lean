import ChaplyginBlowup.SobolevTaylorHighFrequency
import ChaplyginBlowup.SobolevTaylorLowFrequency
import ChaplyginBlowup.SobolevTaylorLowestInput
import ChaplyginBlowup.SobolevOrderReduction

/-! Combine the real Taylor sum and the same low-frequency remainder.
The resulting spatial representative is the actual scalar composition. -/

noncomputable section

open MeasureTheory Filter FourierTransform
open scoped ContDiff FourierTransform SchwartzMap ENNReal

namespace ChaplyginBlowup.Sobolev

private theorem IsWeightedTransform.add_components {s : ℝ} {u₀ u₁ g₀ g₁ : SpatialL2}
    (h₀ : IsWeightedTransform s u₀ g₀) (h₁ : IsWeightedTransform s u₁ g₁) :
    IsWeightedTransform s (u₀+u₁) (g₀+g₁) := by
  have hF : 𝓕 (u₀+u₁) = 𝓕 u₀+𝓕 u₁ := (fourierCLM ℂ SpatialL2).map_add _ _
  rw [IsWeightedTransform,hF]
  filter_upwards [h₀,h₁,Lp.coeFn_add g₀ g₁,Lp.coeFn_add (𝓕 u₀) (𝓕 u₁)] with x hx hy hf hg
  rw [hf,hg]
  change g₀ x+g₁ x = weight s x • ((𝓕 u₀) x+(𝓕 u₁) x)
  rw [hx,hy,smul_add]

set_option maxHeartbeats 4300000 in
theorem exists_scalarTaylorComposition_fourier_bound {s : ℝ} (m : ℕ)
    (hs : 0 < s) (hsm : s < (m:ℝ)) {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : ℝ → ℝ), ContDiff ℝ ∞ G → G 0 = 0 →
      (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ A) →
      (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (fderiv ℝ G) x‖ ≤ A) →
      ∀ (f : 𝓢(Space,ℝ)), (∀ x, ‖f x‖ ≤ B) →
      let z := f.postcompCLM Complex.ofRealCLM
      ∀ g : SpatialL2, IsWeightedTransform s (z.toLp 2) g →
      ∃ x b : SpatialL2, (x : Space → ℂ) =ᵐ[volume] (fun y => (G (f y) : ℂ)) ∧
        IsWeightedTransform s x b ∧ ‖b‖ ≤ C*‖g‖ := by
  let U := 1+(∫ y : Space, ‖taylorKernel y‖)*B
  have hU : 1 ≤ U := le_add_of_nonneg_right (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) hB)
  obtain ⟨D,hD,low⟩ := exists_lowFrequencyComposition_fourier_bound m hU hA
  obtain ⟨H,hH,high⟩ := exists_real_taylor_high_frequency_bound m hs hsm hB hA
  let K := (12*Real.pi)^m
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let C := D*K+H
  refine ⟨C,add_nonneg (mul_nonneg hD hK) hH,?_⟩
  intro G hG hZero outer jets f hf z g hg
  have hBound (x : ℝ) : ‖fderiv ℝ G x‖ ≤ A := by
    have h := jets 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero] at h
  let S := taylorLowPassℝ 0 f
  let V := K*‖z.toLp 2‖
  have hV : 0 ≤ V := mul_nonneg hK (norm_nonneg _)
  have hSup : lpNorm S ∞ volume ≤ U := (lpNorm_taylorLowPassℝ_top_le hB f hf).trans
    (le_add_of_nonneg_left zero_le_one)
  have hT (k : ℕ) (hk : k ≤ m) :
      MemLp (iteratedFDeriv ℝ k S) 2 volume ∧ lpNorm (iteratedFDeriv ℝ k S) 2 volume ≤ V :=
    taylorLowPassℝ_zero_tensors_le f m k hk
  obtain ⟨x₀,g₀,h₀,k₀,c₀⟩ := low G hG hZero hBound outer (S.smooth ⊤) (S.memLp ∞ volume) hSup
    hV (fun k hk => (hT k hk).1) (fun k hk => (hT k hk).2)
  obtain ⟨b₀,k₀',c₀'⟩ := IsWeightedTransform.exists_lower_norm_le hsm.le k₀
  obtain ⟨x₁,g₁,h₁,k₁,c₁⟩ := high G hG jets f hf g hg
  refine ⟨x₀+x₁,b₀+g₁,?_,IsWeightedTransform.add_components k₀' k₁,?_⟩
  · filter_upwards [Lp.coeFn_add x₀ x₁,h₀,h₁] with y hsum hy₀ hy₁
    rw [hsum,Pi.add_apply,hy₀,hy₁,← Complex.ofReal_add]
    congr 1
    dsimp only [S]
    ring
  · have l2 := IsWeightedTransform.physical_norm_le hs.le hg
    calc
      _ ≤ ‖b₀‖+‖g₁‖ := norm_add_le _ _
      _ ≤ D*V+H*‖g‖ := add_le_add (c₀'.trans c₀) c₁
      _ ≤ D*(K*‖g‖)+H*‖g‖ := add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left l2 hK) hD) le_rfl
      _ = _ := by dsimp only [C]; ring

end ChaplyginBlowup.Sobolev
