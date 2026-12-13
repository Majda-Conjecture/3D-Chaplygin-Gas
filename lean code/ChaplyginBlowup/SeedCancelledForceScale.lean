import ChaplyginBlowup.SeedSecondTransverseForceBudget
import ChaplyginBlowup.SeedPolynomialScaleArithmetic

noncomputable section
open ContinuousLinearMap
namespace ChaplyginBlowup.Seed

/-- The separated amplitude, angular scale and spatial radius of the
five terms in the cancelled velocity force are all polynomial in X. -/
theorem cancelled_force_scale (b d q p : ℕ) (C G D M R : ℝ) :
    ∃ e : ℕ, ∀ X ≥ (2:ℝ),
      let H := C*X^d
      let Z := X^q
      let Y := secondTransverseDataScale D R H Z
      let price := secondTransverseForceAmplitude b G H M Y Z
      price+‖fst ℝ Space ℝ‖*X^p ≤ X^e ∧ max (16*Z) (X^p) ≤ X^e ∧ max (8*Y) (X^p) ≤ X^e := by
  let H (X : ℝ) := C*X^d
  let Z (X : ℝ) := X^q
  let Y (X : ℝ) := secondTransverseDataScale D R (H X) (Z X)
  let A (X : ℝ) := secondTransverseForceAmplitude b G (H X) M (Y X) (Z X)+‖fst ℝ Space ℝ‖*X^p
  let ang (X : ℝ) := max (16*Z X) (X^p)
  let rad (X : ℝ) := max (8*Y X) (X^p)
  have hh : HasSeedScalePowerBound H := (HasSeedScalePowerBound.const _).mul (HasSeedScalePowerBound.coordinate.pow _)
  have hz : HasSeedScalePowerBound Z := HasSeedScalePowerBound.coordinate.pow _
  have hp := HasSeedScalePowerBound.coordinate.pow p
  have hy : HasSeedScalePowerBound Y := ((HasSeedScalePowerBound.const (1+D+R)).add hh).add
    ((HasSeedScalePowerBound.const 4).mul hz)
  have ha : HasSeedScalePowerBound A := by
    dsimp only [A,secondTransverseForceAmplitude]
    repeat' first | assumption | exact HasSeedScalePowerBound.const _ | apply HasSeedScalePowerBound.add
                  | apply HasSeedScalePowerBound.mul
  have hang : HasSeedScalePowerBound ang := ((HasSeedScalePowerBound.const 16).mul hz).max hp
  have hrad : HasSeedScalePowerBound rad := ((HasSeedScalePowerBound.const 8).mul hy).max hp
  obtain ⟨e,cap⟩ := ha.max (hang.max hrad)
  refine ⟨e,?_⟩
  intro X hX H' Z' Y' price
  have bound := (le_abs_self _).trans (cap X hX)
  exact ⟨(le_max_left _ _).trans bound,((le_max_left _ _).trans (le_max_right _ _)).trans bound,
    ((le_max_right _ _).trans (le_max_right _ _)).trans bound⟩

end ChaplyginBlowup.Seed
