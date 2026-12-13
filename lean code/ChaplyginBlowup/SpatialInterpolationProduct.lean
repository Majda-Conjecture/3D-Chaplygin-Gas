import ChaplyginBlowup.WeightedSpatialInterpolation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Data.ENNReal.BigOperators

/-! Apply Hölder to the whole product in one term of the flow
variation. The orders on all factors spend one derivative budget
beyond the first flow derivative. -/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Sobolev

private theorem eLpNorm_finset_prod_le {ι : Type*} (I : Finset ι) (f : ι → Space → ℝ)
    (p : ι → ℝ≥0∞) (μ : Measure Space)
    (hf : ∀ i ∈ I, MemLp (f i) (p i) μ) :
    eLpNorm (∏ i ∈ I, f i) (∑ i ∈ I, (p i)⁻¹)⁻¹ μ ≤ ∏ i ∈ I, eLpNorm (f i) (p i) μ := by
  classical
  induction I using Finset.cons_induction with
  | empty =>
    by_cases h : μ = 0 <;>
      simp [h,eLpNorm_exponent_top,Pi.one_def,eLpNormEssSup_const]
  | cons i I hi ih =>
    have hI : ∀ a ∈ I, MemLp (f a) (p a) μ := fun a ha => hf a (mem_cons_of_mem ha)
    have hProd := MemLp.prod hI
    let q := (∑ a ∈ I, (p a)⁻¹)⁻¹
    have ht : ENNReal.HolderTriple (p i) q ((p i)⁻¹+∑ a ∈ I, (p a)⁻¹)⁻¹ := ⟨by simp [q]⟩
    letI := ht
    rw [prod_cons,prod_cons,sum_cons]
    have hMul := eLpNorm_smul_le_mul_eLpNorm (p := p i) (q := q)
      (r := ((p i)⁻¹+∑ a ∈ I, (p a)⁻¹)⁻¹)
      hProd.1 (hf i (mem_cons_self ..)).1
    change eLpNorm (f i*(∏ a ∈ I, f a)) _ μ ≤ _ at hMul
    exact hMul.trans (mul_le_mul_right (ih hI) _)

/-- The selected exponents put the actual product in weighted L². -/
theorem weighted_interpolationProduct_le {ι : Type*} (I : Finset ι)
    (f : ι → Space → ℝ) (μ : Measure Space) {m : ℕ} (hm : 0 < m)
    (r : ι → ℕ) (hr : ∑ i ∈ I, r i = m)
    (hf : ∀ i ∈ I, MemLp (f i) (spatialInterpolationExponent m (r i)) μ) :
    eLpNorm (∏ i ∈ I, f i) 2 μ ≤
      ∏ i ∈ I, eLpNorm (f i) (spatialInterpolationExponent m (r i)) μ := by
  have hExp : (∑ i ∈ I, (spatialInterpolationExponent m (r i))⁻¹)⁻¹ = 2 := by
    simp only [spatialInterpolationExponent,inv_inv]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),← Finset.sum_div,
      ← Nat.cast_sum,hr]
    have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    rw [show (m:ℝ)/(2*(m:ℝ)) = (1:ℝ)/2 by field_simp [hm']]
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 1/2)]
    norm_num
  simpa only [hExp] using eLpNorm_finset_prod_le I f (fun i => spatialInterpolationExponent m (r i)) μ hf

/-- The order-dependent constants of all factors in one partition
cost at most `K^(m^2/2)` together. -/
theorem prod_countedInterpolationCost_le {ι : Type*} (I : Finset ι)
    {m : ℕ} (r : ι → ℕ) (hr : ∑ i ∈ I, r i = m) {K : ℝ} (hK : 1 ≤ K) :
    (∏ i ∈ I, K^((r i:ℝ)*((m:ℝ)-r i)/2)) ≤ K^((m:ℝ)^2/2) := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hSum : (∑ i ∈ I, (r i:ℝ)) = (m:ℝ) := by exact_mod_cast hr
  rw [← Real.rpow_sum_of_pos hK']
  apply Real.rpow_le_rpow_of_exponent_le hK
  calc
    _ ≤ ∑ i ∈ I, (r i:ℝ)*(m:ℝ)/2 := by
      exact sum_le_sum fun i _ => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (by norm_num)
    _ = _ := by rw [← Finset.sum_div,← Finset.sum_mul,hSum]; ring

end ChaplyginBlowup.Sobolev
