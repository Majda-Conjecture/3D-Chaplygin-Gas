import ChaplyginBlowup.Ray
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The first two derivatives of the physical phase graph come from
the same transported covector and its first spatial derivative. -/

noncomputable section

open Set ContinuousLinearMap ContinuousMultilinearMap InnerProductSpace
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 3500000 in
theorem physicalPhaseGraph_two_spatial_derivatives
    {φ : Space → ℝ} {m : Space → Space} {D : ℝ} (hD : 1 ≤ D)
    (hφ : ContDiff ℝ ∞ φ) (hm : ContDiff ℝ ∞ m)
    (hDer : ∀ y, HasFDerivAt φ ((toDual ℝ Space) (m y)) y)
    (x : Space) (hm₀ : ‖m x‖ ≤ D) (hm₁ : ‖fderiv ℝ m x‖ ≤ D) :
    ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y : Space => (y,φ y)) x‖ ≤ D^i := by
  let L := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let Id := ContinuousLinearMap.id ℝ Space
  have hOp : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    simpa only [L, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, (toDual ℝ Space).norm_map,one_mul] using le_refl ‖w‖
  have hId (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2) :
      ‖iteratedFDeriv ℝ i (fun y : Space => y) x‖ ≤ D := by
    change ‖iteratedFDeriv ℝ i Id x‖ ≤ D
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · rw [norm_iteratedFDeriv_one,Id.fderiv]
      exact (norm_id_le (𝕜 := ℝ) (E := Space)).trans hD
    · rw [← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ Id = fun _ => Id from funext fun _ => Id.fderiv,
        iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      exact zero_le_one.trans hD
  have hPhi (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2) :
      ‖iteratedFDeriv ℝ i φ x‖ ≤ D := by
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · rw [norm_iteratedFDeriv_one,(hDer x).fderiv,(toDual ℝ Space).norm_map]
      exact hm₀
    · have hφ' : fderiv ℝ φ = L ∘ m := funext fun y => (hDer y).fderiv
      rw [← norm_iteratedFDeriv_fderiv,hφ']
      have oneTop : (1:ℕ) ≤ (∞:ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl 1
      have h := L.norm_iteratedFDeriv_comp_left (x := x) hm.contDiffAt oneTop
      simp only [norm_iteratedFDeriv_one] at h
      simpa only [norm_iteratedFDeriv_one] using
        h.trans ((mul_le_of_le_one_left (norm_nonneg _) hOp).trans hm₁)
  intro i hi hi'
  change ‖iteratedFDeriv ℝ i (fun y : Space => (id y,φ y)) x‖ ≤ D^i
  rw [iteratedFDeriv_prodMk contDiff_id.contDiffAt hφ.contDiffAt
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)]
  have h := ContinuousMultilinearMap.opNorm_le_bound
    (f := (iteratedFDeriv ℝ i (fun y : Space => y) x).prod (iteratedFDeriv ℝ i φ x))
    (zero_le_one.trans hD) (fun y => by
      change ‖((iteratedFDeriv ℝ i (fun y : Space => y) x) y,(iteratedFDeriv ℝ i φ x) y)‖ ≤ _
      exact norm_prod_le_iff.mpr ⟨
        ContinuousMultilinearMap.le_of_opNorm_le (hId i hi hi') y,
        ContinuousMultilinearMap.le_of_opNorm_le (hPhi i hi hi') y⟩)
  exact h.trans (by simpa only [pow_one] using pow_le_pow_right₀ hD hi)

end ChaplyginBlowup.Acoustic
