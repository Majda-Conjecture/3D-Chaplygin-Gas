import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-! Bounded operator-valued coefficients acting on actual L² fields. -/

noncomputable section

open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

section Bounded

variable {X E F G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (μ : Measure X)

def operatorFieldOnL2 :
    Lp (E →L[ℝ] F) ∞ μ →L[ℝ] (Lp E 2 μ →L[ℝ] Lp F 2 μ) :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).holderL μ ∞ 2 2

theorem operatorFieldOnL2_ae (A : Lp (E →L[ℝ] F) ∞ μ) (u : Lp E 2 μ) :
    (operatorFieldOnL2 μ A u : X → F) =ᵐ[μ] fun x => A x (u x) :=
  ContinuousLinearMap.coeFn_holder _ _ _

theorem operatorFieldOnL2_norm (A : Lp (E →L[ℝ] F) ∞ μ) :
    ‖operatorFieldOnL2 μ A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro u
  let I := ContinuousLinearMap.id ℝ (E →L[ℝ] F)
  have h : ‖operatorFieldOnL2 μ A u‖ ≤ ‖I‖ * ‖A‖ * ‖u‖ :=
    ContinuousLinearMap.norm_holder_apply_apply_le (r := 2) I A u
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact h.trans (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hI (norm_nonneg A)) (norm_nonneg u))

theorem operatorFieldOnL2_compare (A : Lp (E →L[ℝ] F) ∞ μ) (B : Lp (E →L[ℝ] G) ∞ μ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ x ∂μ, ∀ y : E, ‖A x y‖ ≤ c * ‖B x y‖)
    (u : Lp E 2 μ) :
    ‖operatorFieldOnL2 μ A u‖ ≤ c * ‖operatorFieldOnL2 μ B u‖ := by
  have hh : ∀ᵐ x ∂μ, ‖operatorFieldOnL2 μ A u x‖ ≤ c * ‖operatorFieldOnL2 μ B u x‖ := by
    filter_upwards [h,operatorFieldOnL2_ae μ A u,operatorFieldOnL2_ae μ B u] with x hx ha hb
    rw [ha,hb]
    exact hx (u x)
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 2
  have hf : ENNReal.ofReal c * eLpNorm (operatorFieldOnL2 μ B u) 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (operatorFieldOnL2 μ B u))
  rw [Lp.norm_def,Lp.norm_def,← ENNReal.toReal_ofReal hc,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hf he

theorem operatorFieldOnL2_left_inverse (A : Lp (E →L[ℝ] F) ∞ μ) (B : Lp (F →L[ℝ] E) ∞ μ)
    (h : ∀ᵐ x ∂μ, ∀ y : E, B x (A x y) = y) (u : Lp E 2 μ) :
    operatorFieldOnL2 μ B (operatorFieldOnL2 μ A u) = u := by
  apply Lp.ext
  filter_upwards [h,operatorFieldOnL2_ae μ A u,operatorFieldOnL2_ae μ B (operatorFieldOnL2 μ A u)]
    with x hx ha hb
  rw [hb,ha,hx]

end Bounded

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X)

theorem operatorFieldOnL2_quadratic_le (A : Lp (E →L[ℝ] E) ∞ μ)
    {C : ℝ} (hA : ∀ᵐ x ∂μ, ∀ v : E, ⟪A x v,v⟫ ≤ C*‖v‖^2) (u : Lp E 2 μ) :
    ⟪operatorFieldOnL2 μ A u,u⟫ ≤ C*‖u‖^2 := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (operatorFieldOnL2 μ A u) u
  have hu : Integrable (fun x => ‖u x‖^2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) u u
  have hs : ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [L2.inner_def,hs,← integral_const_mul]
  apply integral_mono_ae hi (hu.const_mul C)
  filter_upwards [hA,operatorFieldOnL2_ae μ A u] with x hx ha
  rw [ha]
  exact hx (u x)

end ChaplyginBlowup
