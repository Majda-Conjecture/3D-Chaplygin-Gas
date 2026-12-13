import ChaplyginBlowup.SeedInitialDensityGraph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Sum the actual finite longitudinal sound profiles before taking
the inverse sound speed and the original initial phase graph. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

set_option maxHeartbeats 20500000 in
theorem exists_seedInitial_densitySeriesHs_le {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (m : ℕ) (hsm : s < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {freq A : ℝ}, 1 ≤ freq → 0 ≤ A →
      ∀ (N : ℕ) (V : ℕ → Space × ℝ → ℝ) {K : Set Space}, IsCompact K →
      let J := Finset.Icc 2 N
      let B := (J.card:ℝ)*A
      let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
      let q (z : Space × ℝ) := ∑ j ∈ J, (freq⁻¹)^j * V j z
      (∀ j ∈ J, ContDiff ℝ ∞ (V j)) →
      (∀ j ∈ J, ∀ x, Function.Periodic (fun θ => V j (x,θ)) p) →
      (∀ j ∈ J, ∀ x θ, x ∉ K → V j (x,θ) = 0) →
      (∀ j ∈ J, ∀ k ≤ m+1,
        (∀ z, ‖iteratedFDeriv ℝ k (V j) z‖ ≤ A) ∧ eLpNorm (iteratedFDeriv ℝ k (V j)) 2 ν ≤ ENNReal.ofReal A) →
      B*(freq⁻¹)^2 ≤ 1/2 →
      (hsSq s (fun x => (1+q (x,freq*x 0))⁻¹-1))^(1/2:ℝ) ≤ ENNReal.ofReal (C*B*freq^(s-2)) := by
  obtain ⟨C,hC,hTrace⟩ := exists_hsSq_initialDensityGraph_real_bound hp hs (L := 1) le_rfl m hsm
  refine ⟨C,hC,?_⟩
  intro freq A hfreq hA N V K hK J B ν q hV hPer hOff hBudget hSmall
  have hf : 0 < freq := zero_lt_one.trans_le hfreq
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hA
  let c (j : ℕ) := (freq⁻¹)^j
  let U (j : ℕ) : Space × ℝ → ℝ := c j • V j
  have hU (j : ℕ) (hj : j ∈ J) : ContDiff ℝ ∞ (U j) := (hV j hj).const_smul (c j)
  have hq : q = fun z => ∑ j ∈ J, U j z := rfl
  have hQc : ContDiff ℝ ∞ q := by rw [hq]; exact ContDiff.sum hU
  have hc (j : ℕ) : 0 ≤ c j := pow_nonneg (inv_nonneg.mpr hf.le) _
  have hPower (j : ℕ) (hj : j ∈ J) : c j ≤ (freq⁻¹)^2 :=
    pow_le_pow_of_le_one (inv_nonneg.mpr hf.le) (inv_le_one_of_one_le₀ hfreq) (Finset.mem_Icc.mp hj).1
  have hSum : ∑ _j ∈ J, (freq⁻¹)^2*A = B*(freq⁻¹)^2 := by
    rw [sum_const,nsmul_eq_mul]
    dsimp only [B]
    ring
  have hDer (k : ℕ) : iteratedFDeriv ℝ k q = ∑ j ∈ J, c j • iteratedFDeriv ℝ k (V j) := by
    rw [hq,iteratedFDeriv_sum (fun j hj => (hU j hj).of_le (by exact ENat.natCast_le_of_coe_top_le_withTop le_rfl k))]
    apply sum_congr rfl
    intro j hj
    funext z
    exact iteratedFDeriv_const_smul_apply ((hV j hj).contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))
  have hSup (k : ℕ) (hk : k ≤ m+1) (z : Space × ℝ) :
      ‖iteratedFDeriv ℝ k q z‖ ≤ B*(freq⁻¹)^2 := by
    rw [hDer k,Finset.sum_apply,← hSum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (hc j)]
    exact mul_le_mul (hPower j hj) ((hBudget j hj k hk).1 z) (norm_nonneg _) (sq_nonneg _)
  have hL2 (k : ℕ) (hk : k ≤ m+1) :
      eLpNorm (iteratedFDeriv ℝ k q) 2 ν ≤ ENNReal.ofReal (B*(freq⁻¹)^2) := by
    rw [hDer k]
    have hUₖ (j : ℕ) (hj : j ∈ J) : Continuous (c j • iteratedFDeriv ℝ k (V j)) :=
      ((hV j hj).continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).const_smul _
    refine (eLpNorm_sum_le (fun j hj => (hUₖ j hj).aestronglyMeasurable) (by norm_num)).trans ?_
    rw [← hSum,ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (sq_nonneg _) hA)]
    refine sum_le_sum fun j hj => ?_
    rw [eLpNorm_const_smul (c j) (iteratedFDeriv ℝ k (V j)) 2 ν,
      Real.enorm_of_nonneg (hc j),ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hPower j hj)) (hBudget j hj k hk).2
  apply hTrace hfreq hB hQc ?_ ?_ ?_ ?_ hL2
  · intro x θ
    have hval : |q (x,θ)| ≤ B*(freq⁻¹)^2 := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (hSup 0 (Nat.zero_le _) (x,θ))
    exact hval.trans hSmall
  · intro x θ
    change (∑ j ∈ J, c j * V j (x,θ+p)) = ∑ j ∈ J, c j * V j (x,θ)
    exact sum_congr rfl fun j hj => congrArg (c j * ·) (hPer j hj x θ)
  · refine ⟨K,hK,fun x θ hx => ?_⟩
    exact sum_eq_zero fun j hj => by rw [hOff j hj x θ hx,mul_zero]
  · intro k hk z
    exact (hSup k hk z).trans (hSmall.trans (by norm_num))

end ChaplyginBlowup.Seed
