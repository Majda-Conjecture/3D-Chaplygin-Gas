import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At the first outer frequency, the finite-profile enthalpy Hessian
has the manuscript's absolute scale. The parent, leading wave and
finite-profile error use their separate bounds. -/

noncomputable section

namespace ChaplyginBlowup.Seed

theorem first_packet_enthalpy_hessian_absolute_budget
    {μ X height Ch Kgrad Y freq Cerr : ℝ}
    (hμ : 0 < μ) (hX : 1 ≤ X) (hHeight : 1 ≤ height)
    (hCh : 0 ≤ Ch) (hY : 1 ≤ Y) (hFreq : Y^4 = freq)
    (hMach : μ⁻¹ ≤ Y) (hCerr : Cerr ≤ Y) :
    let A₀ := X^(1000:ℕ)
    let S := 64*Real.exp 6+1
    Ch*μ^2*A₀+2*(Kgrad*(μ*A₀))*(S*μ*height)+Cerr*(freq⁻¹+(freq⁻¹)^2) ≤
      (Ch+2*Kgrad*S+2)*(μ^2*A₀*height) := by
  intro A₀ S
  have hYpos := zero_lt_one.trans_le hY
  have hf : 1 ≤ freq := (show (1:ℝ) ≤ Y^4 from one_le_pow₀ hY).trans_eq hFreq
  have hfInv : 0 ≤ freq⁻¹ := inv_nonneg.mpr (zero_le_one.trans hf)
  have hfInvle : freq⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf
  have hInv : Y⁻¹ ≤ μ := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hμ) hMach
  have hCube : (Y⁻¹)^3 ≤ μ^2 := calc
    _ = (Y⁻¹)^2*Y⁻¹ := by ring
    _ ≤ (Y⁻¹)^2 := mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ hY)
    _ ≤ μ^2 := pow_le_pow_left₀ (inv_nonneg.mpr hYpos.le) hInv 2
  have err : Cerr*(freq⁻¹+(freq⁻¹)^2) ≤ 2*μ^2 := calc
    _ ≤ Y*(freq⁻¹+(freq⁻¹)^2) :=
      mul_le_mul_of_nonneg_right hCerr (add_nonneg hfInv (sq_nonneg _))
    _ ≤ Y*(freq⁻¹+freq⁻¹) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_of_le_one_right hfInv hfInvle)) hYpos.le
    _ = 2*(Y⁻¹)^3 := by
      rw [← hFreq]
      field_simp [hYpos.ne'] <;> ring
    _ ≤ 2*μ^2 := mul_le_mul_of_nonneg_left hCube zero_le_two
  have hA₀ : 1 ≤ A₀ := one_le_pow₀ hX
  have hParent : Ch*μ^2*A₀ ≤ Ch*(μ^2*A₀*height) := calc
    _ ≤ (Ch*μ^2*A₀)*height :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg hCh (sq_nonneg _))
        (zero_le_one.trans hA₀)) hHeight
    _ = _ := by ring
  have hErr : 2*μ^2 ≤ 2*(μ^2*A₀*height) := by
    have hScale : 1 ≤ A₀*height := one_le_mul_of_one_le_of_one_le hA₀ hHeight
    rw [mul_assoc (μ^2) A₀ height]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg μ) hScale) zero_le_two
  calc
    _ ≤ Ch*(μ^2*A₀*height)+2*(Kgrad*(μ*A₀))*(S*μ*height)+2*(μ^2*A₀*height) :=
      add_le_add (add_le_add hParent le_rfl) (err.trans hErr)
    _ = _ := by ring

end ChaplyginBlowup.Seed
