import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic

/-! A variational theorem in a real Hilbert space. The application to the constrained displacement space is treated separately. -/
noncomputable section
open InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Variational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem solution_bound (B : H →L[ℝ] H →L[ℝ] ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hc : ∀ u, κ * ‖u‖^2 ≤ B u u) (ℓ : H →L[ℝ] ℝ) {u : H}
    (hu : ∀ w, B u w = ℓ w) : ‖u‖ ≤ κ⁻¹ * ‖ℓ‖ := by
  by_cases hz : u = 0
  · simpa [hz] using mul_nonneg (inv_nonneg.mpr hκ.le) (norm_nonneg ℓ)
  have h : (κ * ‖u‖) * ‖u‖ ≤ ‖ℓ‖ * ‖u‖ := calc
    _ = κ * ‖u‖^2 := by ring
    _ ≤ B u u := hc u
    _ = ℓ u := hu u
    _ ≤ ‖ℓ u‖ := le_abs_self _
    _ ≤ ‖ℓ‖ * ‖u‖ := ℓ.le_opNorm u
  exact (le_inv_mul_iff₀ hκ).mpr ((mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz)).mp h)

/-- The variational identity determines u uniquely, and this same u satisfies the norm bound with coercivity constant κ. -/
theorem lax_milgram [CompleteSpace H] (B : H →L[ℝ] H →L[ℝ] ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hc : ∀ u, κ * ‖u‖^2 ≤ B u u) (ℓ : H →L[ℝ] ℝ) :
    ∃ u : H, (∀ w, B u w = ℓ w) ∧ ‖u‖ ≤ κ⁻¹ * ‖ℓ‖ ∧
      ∀ v : H, (∀ w, B v w = ℓ w) → v = u := by
  have hco : IsCoercive B := ⟨κ, hκ, fun u => by simpa only [pow_two, mul_assoc] using hc u⟩
  let L := hco.continuousLinearEquivOfBilin
  let y := (toDual ℝ H).symm ℓ
  let u := L.symm y
  have he (w : H) : B u w = ℓ w := calc
    _ = ⟪L u,w⟫ := (hco.continuousLinearEquivOfBilin_apply u w).symm
    _ = ⟪y,w⟫ := by rw [show L u = y from L.apply_symm_apply _]
    _ = _ := toDual_symm_apply
  refine ⟨u, he, solution_bound B hκ hc ℓ he, ?_⟩
  intro v hv
  have hy : y = L v := hco.unique_continuousLinearEquivOfBilin (fun w => toDual_symm_apply.trans (hv w).symm)
  exact L.injective (hy.symm.trans (L.apply_symm_apply y).symm)

end ChaplyginBlowup.Variational
