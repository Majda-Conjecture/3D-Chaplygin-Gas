import ChaplyginBlowup.SpatialOperatorEntries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Read the actual matrix jets in the Hilbert space of their entries.
The conversion costs a fixed constant and preserves the physical weight. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

theorem weightedFlow_matrixEntries_orderEnvelope
    {C G : ℝ} (hG : 1 ≤ G) {μ : Measure Space} {χ : Space → ℝ} (hχ : ∀ x, 0 ≤ χ x)
    {F : Space → Space →L[ℝ] Space} (hF : ContDiff ℝ ∞ F) :
    let L := spatialOperatorEntries
    (∀ m, MemLp (iteratedFDeriv ℝ m F) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m F) 2 μ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    (∀ m x, χ x*‖iteratedFDeriv ℝ m F x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    ∀ (m : ℕ), let J := iteratedFDeriv ℝ m (L ∘ F)
      let B := Real.exp ((C+‖L‖)*G*((m:ℝ)+1)^16)
      MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, χ x*‖J x‖ ≤ B := by
  intro L hL2 hWeighted m J B
  let U := iteratedFDeriv ℝ m F
  have hOrder := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hJ (x : Space) : ‖J x‖ ≤ ‖L‖*‖U x‖ := L.norm_iteratedFDeriv_comp_left hF.contDiffAt hOrder
  have hMem : MemLp (‖L‖ • U) 2 μ := (hL2 m).1.const_smul _
  have hDom : ∀ x, ‖J x‖ ≤ ‖(‖L‖ • U) x‖ := by
    intro x
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg L)]
    exact hJ x
  have hCont := (L.contDiff.comp hF).continuous_iteratedFDeriv hOrder
  have hFactor : ‖L‖*Real.exp (C*G*((m:ℝ)+1)^16) ≤ B := by
    have hExp : ‖L‖ ≤ Real.exp ‖L‖ :=
      (le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1)).trans (Real.add_one_le_exp ‖L‖)
    refine (mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hX : 1 ≤ ((m:ℝ)+1)^16 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) m))
    have hCost := le_mul_of_one_le_right (norm_nonneg L) (one_le_mul_of_one_le_of_one_le hG hX)
    change ‖L‖+C*G*((m:ℝ)+1)^16 ≤ (C+‖L‖)*G*((m:ℝ)+1)^16
    rw [add_mul, add_mul, mul_assoc ‖L‖]
    calc
      _ = C*G*((m:ℝ)+1)^16+‖L‖ := add_comm _ _
      _ ≤ _ := add_le_add le_rfl hCost
  refine ⟨hMem.norm.mono' hCont.aestronglyMeasurable (Eventually.of_forall hDom), ?_, ?_⟩
  · have hNorm := lpNorm_mono_real hMem.norm hDom
    rw [lpNorm_norm hMem.1, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (norm_nonneg L)] at hNorm
    exact hNorm.trans ((mul_le_mul_of_nonneg_left (hL2 m).2 (norm_nonneg L)).trans hFactor)
  · intro x
    exact ((mul_le_mul_of_nonneg_left (hJ x) (hχ x)).trans_eq (by ac_rfl)).trans
      ((mul_le_mul_of_nonneg_left (hWeighted m x) (norm_nonneg L)).trans hFactor)

end ChaplyginBlowup.Acoustic
