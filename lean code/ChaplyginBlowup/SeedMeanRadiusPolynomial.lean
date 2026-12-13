import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mean energy loss depends polynomially on the input Gevrey
radius and budgets when the prepared background is fixed. -/

noncomputable section

namespace ChaplyginBlowup.Seed

theorem exists_seedMean_radius_polynomialBounds {τ R k c a e : ℝ}
    (hτ : 0 ≤ τ) (hR : 0 < R) (hk : 0 ≤ k) (hc : 0 ≤ c) (ha : 0 ≤ a) (he : 0 ≤ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Rₛ g d : ℝ}, 0 < Rₛ → 0 ≤ g → 0 ≤ d →
      let r₀ := min (6*Rₛ)⁻¹ (1/(24*R))*Real.exp (-k*τ)
      let C₀ := g*τ*Real.exp (c*τ)
      let C₁ := (g+((a/r₀+e)*C₀+d)*τ)*Real.exp (c*τ)
      0 < r₀ ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ (r₀/4)⁻¹ ≤ C*(1+Rₛ) ∧
        C₀ ≤ C*g ∧ C₁ ≤ C*(g+d)*(1+Rₛ) := by
  let H := (6+24*R)*Real.exp (k*τ)
  let B := τ*Real.exp (c*τ)
  let A := a*H+e
  let E := (1+τ+A*B*τ)*Real.exp (c*τ)
  let C := 1+(4*H+B+E)
  have hH : 0 < H := by dsimp only [H]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Rₛ g d hRₛ hg hd r₀ C₀ C₁
  have hD₀ : 0 < (6*Rₛ)⁻¹ := by positivity
  have hD₁ : 0 < 1/(24*R) := by positivity
  have hr₀ : 0 < r₀ := mul_pos (lt_min hD₀ hD₁) (Real.exp_pos _)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hInput : (min (6*Rₛ)⁻¹ (1/(24*R)))⁻¹ ≤ 6*Rₛ+24*R := by
    rcases le_total (6*Rₛ)⁻¹ (1/(24*R)) with h | h
    · rw [min_eq_left h,inv_inv]
      linarith only [hR.le]
    · rw [min_eq_right h,one_div,inv_inv]
      linarith only [hRₛ.le]
  have hInv : r₀⁻¹ ≤ H*(1+Rₛ) := by
    calc
      r₀⁻¹ = (min (6*Rₛ)⁻¹ (1/(24*R)))⁻¹*Real.exp (k*τ) := by
        dsimp only [r₀]
        rw [neg_mul,Real.exp_neg]
        field_simp [(lt_min hD₀ hD₁).ne',(Real.exp_pos (k*τ)).ne'] <;> ring
      _ ≤ (6*Rₛ+24*R)*Real.exp (k*τ) :=
        mul_le_mul_of_nonneg_right hInput (Real.exp_nonneg _)
      _ ≤ H*(1+Rₛ) := by
        dsimp only [H]
        rw [mul_right_comm]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        nlinarith only [mul_nonneg hR.le hRₛ.le]
  have hInv₄ : (r₀/4)⁻¹ ≤ C*(1+Rₛ) := by
    rw [show (r₀/4)⁻¹ = 4*r₀⁻¹ by field_simp [hr₀.ne'] <;> ring]
    calc
      4*r₀⁻¹ ≤ 4*(H*(1+Rₛ)) := mul_le_mul_of_nonneg_left hInv (by norm_num)
      _ = (4*H)*(1+Rₛ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  have hBase : C₀ = g*B := by dsimp only [C₀,B]; ring
  have hAmp : C₀ ≤ C*g := by
    rw [hBase,mul_comm g B]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hg
  have hLin : a/r₀+e ≤ A*(1+Rₛ) := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul_of_nonneg_left hInv ha
    dsimp only [A]
    nlinarith only [h,mul_nonneg he hRₛ.le]
  have hProduct : (a/r₀+e)*C₀ ≤ (A*B)*(g+d)*(1+Rₛ) := by
    calc
      _ ≤ (A*(1+Rₛ))*C₀ := mul_le_mul_of_nonneg_right hLin hC₀
      _ = (A*B)*g*(1+Rₛ) := by rw [hBase]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd) (mul_nonneg hA hB)) (by positivity)
  have hTotal : g+d ≤ (g+d)*(1+Rₛ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show 1 ≤ 1+Rₛ by linarith) (add_nonneg hg hd)
  have hStep : g+((a/r₀+e)*C₀+d)*τ ≤ (1+τ+A*B*τ)*(g+d)*(1+Rₛ) := by
    have hLeft : g ≤ (g+d)*(1+Rₛ) := (le_add_of_nonneg_right hd).trans hTotal
    have hRight : d ≤ (g+d)*(1+Rₛ) := (le_add_of_nonneg_left hg).trans hTotal
    have h := mul_le_mul_of_nonneg_right (add_le_add hProduct hRight) hτ
    exact (add_le_add hLeft h).trans_eq (by ring)
  have hAmp₁ : C₁ ≤ C*(g+d)*(1+Rₛ) := by
    calc
      C₁ ≤ ((1+τ+A*B*τ)*(g+d)*(1+Rₛ))*Real.exp (c*τ) :=
        mul_le_mul_of_nonneg_right hStep (Real.exp_nonneg _)
      _ = E*(g+d)*(1+Rₛ) := by dsimp only [E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (add_nonneg hg hd)) (by positivity)
  exact ⟨hr₀,hC₀,hC₁,hInv₄,hAmp,hAmp₁⟩

end ChaplyginBlowup.Seed
