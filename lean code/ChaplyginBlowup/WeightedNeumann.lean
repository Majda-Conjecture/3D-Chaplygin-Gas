import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The common fixed point and its zero-order bound for weighted conjugation. -/

noncomputable section

open ContinuousLinearMap

namespace ChaplyginBlowup

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A single bounded linear solution map for the weighted equation, with
the same solution and radius for every forcing in the source space. -/
theorem exists_weightedNeumannInverse (G : Y →L[ℝ] X) (E : X →L[ℝ] Y)
    {I C T R : ℝ} (hI : 0 ≤ I)
    (hG : ‖G‖ ≤ I) (hE : ‖E‖ ≤ C * Real.sqrt T / R)
    (hSmall : I * (C * Real.sqrt T / R) ≤ 1 / 2) :
    ∃ L : Y →L[ℝ] X, ‖L‖ ≤ 2 * I ∧
      ∀ q : Y, L q = G (q + E (L q)) ∧
        ∀ u : X, u = G (q + E u) → u = L q := by
  let N := G.comp E
  have hN : ‖N‖ ≤ 1 / 2 :=
    ((opNorm_comp_le G E).trans (mul_le_mul hG hE (norm_nonneg _) hI)).trans hSmall
  have hN₁ : ‖N‖ < 1 := hN.trans_lt (by norm_num)
  have hUnit : IsUnit (1 - N) := isUnit_one_sub_of_norm_lt_one (x := N) hN₁
  let P := Ring.inverse (1 - N)
  let L := P.comp G
  have hRight (u : X) : (1 - N) (P u) = u := by
    have he := Ring.mul_inverse_cancel (1 - N) hUnit
    exact congrArg (fun A : X →L[ℝ] X => A u) he
  have hLeft (u : X) : P ((1 - N) u) = u := by
    have he := Ring.inverse_mul_cancel (1 - N) hUnit
    exact congrArg (fun A : X →L[ℝ] X => A u) he
  have hEquation (q : Y) : L q = G (q + E (L q)) := by
    have he := hRight (G q)
    change L q - N (L q) = G q at he
    rw [map_add]
    change L q = G q + N (L q)
    calc
      _ = (L q - N (L q)) + N (L q) := by abel
      _ = _ := by rw [he]
  have hOp (q : Y) : ‖L q‖ ≤ (2 * I) * ‖q‖ := by
    have hu : ‖L q‖ ≤ I * ‖q‖ + (1 / 2 : ℝ) * ‖L q‖ := calc
      ‖L q‖ = ‖G q + N (L q)‖ := by
        have he := hEquation q
        rw [map_add] at he
        exact congrArg norm he
      _ ≤ ‖G q‖ + ‖N (L q)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (G.le_of_opNorm_le hG q) (N.le_of_opNorm_le hN (L q))
    nlinarith only [hu]
  refine ⟨L,opNorm_le_bound _ (mul_nonneg (by norm_num) hI) hOp,?_⟩
  intro q
  refine ⟨hEquation q,?_⟩
  intro u hu
  rw [map_add] at hu
  have he : (1 - N) u = G q := by
    change u - N u = G q
    exact sub_eq_iff_eq_add.mpr hu
  exact (hLeft u).symm.trans (congrArg P he)

end ChaplyginBlowup
