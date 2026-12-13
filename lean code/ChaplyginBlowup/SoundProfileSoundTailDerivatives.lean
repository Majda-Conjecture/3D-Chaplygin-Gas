import ChaplyginBlowup.SoundProfilePhaseGraphPointwiseJets

/-! Space derivatives of the true slower sound-speed remainder. The
mean in level two carries no fast derivative, and the other levels
start with at least three powers of the reciprocal frequency. -/

noncomputable section

open Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 10000000 in
theorem phaseGraph_soundTail_derivatives_le {freq C D M : ℝ} (hf : 1 ≤ freq) (hD : 0 ≤ D)
    (N m : ℕ) (x : Space) (z₂ φ : Space → ℝ) (V : ℕ → Space × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hz₂ : ContDiff ℝ ∞ z₂)
    (hV : ∀ i ∈ Finset.Icc 3 N, ContDiff ℝ ∞ (V i))
    (hPhi : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i (fun y => (y,φ y)) x‖ ≤ D^i)
    (hJets : ∀ j ∈ Finset.Icc 3 N, ∀ i ≤ m, ‖iteratedFDeriv ℝ i (V j) (x,freq*φ x)‖ ≤ C)
    (hMean : ‖iteratedFDeriv ℝ m z₂ x‖ ≤ M) :
    let levels := Finset.Icc 3 N
    let r (y : Space) := (freq^2)⁻¹*z₂ y+∑ j ∈ levels, (freq⁻¹)^j*V j (y,freq*φ y)
    ContDiff ℝ ∞ r ∧ ‖iteratedFDeriv ℝ m r x‖ ≤ (freq^2)⁻¹*M+
      (levels.card:ℝ)*((m.factorial:ℝ)*C*D^m)*(freq^m*(freq^3)⁻¹) := by
  intro levels r
  let G (j : ℕ) (y : Space) := V j (y,freq*φ y)
  let F (j : ℕ) : Space → ℝ := (freq⁻¹)^j • G j
  let B : Space → ℝ := (freq^2)⁻¹ • z₂
  let L := (m.factorial:ℝ)*C*D^m*(freq^m*(freq^3)⁻¹)
  have hG (j : ℕ) (hj : j ∈ levels) : ContDiff ℝ ∞ (G j) :=
    (hV j hj).comp (contDiff_id.prodMk (contDiff_const.mul hφ))
  have hF (j : ℕ) (hj : j ∈ levels) : ContDiff ℝ ∞ (F j) := by
    change ContDiff ℝ ∞ (fun y => (freq⁻¹)^j • G j y)
    exact (hG j hj).const_smul ((freq⁻¹)^j)
  have hB : ContDiff ℝ ∞ B := by
    change ContDiff ℝ ∞ (fun y => (freq^2)⁻¹ • z₂ y)
    exact hz₂.const_smul ((freq^2)⁻¹)
  have hS : ContDiff ℝ ∞ (fun y => ∑ j ∈ levels, F j y) := ContDiff.sum hF
  have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hTerm (j : ℕ) (hj : j ∈ levels) : ‖iteratedFDeriv ℝ m (F j) x‖ ≤ L := by
    have h := norm_phaseGraph_iteratedFDeriv_le hf hD hφ (hV j hj) x m (hJets j hj) hPhi
    have hf₀ := inv_nonneg.mpr (zero_le_one.trans hf)
    have hf₁ := (inv_le_one₀ (zero_lt_one.trans_le hf)).mpr hf
    have hn := (Finset.mem_Icc.mp hj).1
    have hPow : (freq⁻¹)^j ≤ (freq⁻¹)^3 := pow_le_pow_of_le_one hf₀ hf₁ hn
    change ‖iteratedFDeriv ℝ m ((freq⁻¹)^j • G j) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((hG j hj).of_le hm).contDiffAt,norm_smul,
      Real.norm_of_nonneg (pow_nonneg hf₀ _)]
    calc
      _ ≤ (freq⁻¹)^3*((m.factorial:ℝ)*C*(freq*D)^m) := mul_le_mul hPow h (norm_nonneg _) (pow_nonneg hf₀ _)
      _ = L := by dsimp only [L]; rw [inv_pow,mul_pow]; ring
  have hBterm : ‖iteratedFDeriv ℝ m B x‖ ≤ (freq^2)⁻¹*M := by
    change ‖iteratedFDeriv ℝ m ((freq^2)⁻¹ • z₂) x‖ ≤ _
    have h₀ : 0 ≤ (freq^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    rw [iteratedFDeriv_const_smul_apply (hz₂.of_le hm).contDiffAt,norm_smul,Real.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left hMean h₀
  refine ⟨hB.add hS,?_⟩
  change ‖iteratedFDeriv ℝ m (B+(fun y => ∑ j ∈ levels, F j y)) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hB.of_le hm).contDiffAt (hS.of_le hm).contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun j hj => ((hF j hj).of_le hm).contDiffAt)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m B x‖+‖∑ j ∈ levels, iteratedFDeriv ℝ m (F j) x‖ := norm_add_le _ _
    _ ≤ (freq^2)⁻¹*M+∑ j ∈ levels, ‖iteratedFDeriv ℝ m (F j) x‖ :=
      add_le_add hBterm (norm_sum_le _ _)
    _ ≤ (freq^2)⁻¹*M+∑ _j ∈ levels, L := add_le_add le_rfl (sum_le_sum hTerm)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,L]; ring

end ChaplyginBlowup.Acoustic
