import ChaplyginBlowup.ConjugatingWeight
import ChaplyginBlowup.AcousticWeightedForces

/-! One spatial radius for the Neumann inverse and the actual Jacobi drift. -/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

/-- The extra drift in the physical equation after conjugating by the spatial weight. -/
def conjugatingWeightDrift (a R : ℝ) (v : SpaceTime → Space) (y : SpaceTime) : ℝ :=
  ⟪gradient (fun x => Real.log (conjugatingWeight a R x)) y.2,v y⟫

set_option maxHeartbeats 2800000 in
/-- A single explicit radius meets the original zero-order smallness and
the ordinary-source Jacobi coercivity loss. -/
theorem exists_conjugatingWeightRadius {T I L C V A κ : ℝ}
    (hT : 0 ≤ T) (hI : 0 ≤ I) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hV : 0 ≤ V) (hA : 0 ≤ A) (hκ : 0 < κ)
    (a : ℝ) (v : SpaceTime → Space) (S : Set SpaceTime)
    (hv : ∀ y ∈ S, ‖v y‖ ≤ V) (hAv : ∀ y ∈ S, ‖velocityJacobian v y‖ ≤ A) :
    ∃ R : ℝ, 1 ≤ R ∧ T ≤ R ∧ L * I * Real.sqrt T / R ≤ 1 / 2 ∧
      ∀ y ∈ S, let b := conjugatingWeightDrift a R v y
        C * T * |b| + C ^ 2 * T ^ 2 * ‖b • velocityJacobian v y‖ ≤ κ / 2 := by
  let P := L * I * Real.sqrt T
  let D := ((C * T + C ^ 2 * T ^ 2 * A) * (|a| * V)) / 2
  let R := 1 + T + 2 * P + 2 * D / κ
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hR₁ : 1 ≤ R := by dsimp only [R]; linarith [div_nonneg (mul_nonneg zero_le_two hD) hκ.le]
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  refine ⟨R,hR₁,?_,?_,?_⟩
  · dsimp only [R]
    linarith [div_nonneg (mul_nonneg zero_le_two hD) hκ.le]
  · apply (div_le_iff₀ hR).mpr
    change P ≤ 1 / 2 * R
    dsimp only [R]
    linarith [div_nonneg (mul_nonneg zero_le_two hD) hκ.le]
  · intro y hy b
    let g := gradient (fun x => Real.log (conjugatingWeight a R x)) y.2
    have hg : ‖g‖ ≤ |a| / (2 * R) := (conjugatingWeight_log_gradient_bounds a hR y.2).1
    have hb : |b| ≤ |a| / (2 * R) * V :=
      (abs_real_inner_le_norm g (v y)).trans
        (mul_le_mul hg (hv y hy) (norm_nonneg _) (by positivity))
    have hnorm : ‖b • velocityJacobian v y‖ ≤ (|a| / (2 * R) * V) * A := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hb (hAv y hy) (norm_nonneg _) (by positivity)
    calc
      _ ≤ C * T * (|a| / (2 * R) * V) + C ^ 2 * T ^ 2 * ((|a| / (2 * R) * V) * A) :=
        add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
          (mul_le_mul_of_nonneg_left hnorm (by positivity))
      _ = D / R := by
        dsimp only [D]
        ring
      _ ≤ κ / 2 := by
        apply (div_le_iff₀ hR).mpr
        have hDR : 2 * D / κ ≤ R := by dsimp only [R]; linarith
        have := (div_le_iff₀ hκ).mp hDR
        nlinarith only [this]

end ChaplyginBlowup.Acoustic
