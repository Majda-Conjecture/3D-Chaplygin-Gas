import ChaplyginBlowup.ConjugatingWeightReciprocalRelative

/-! Derivatives of the reciprocal of the prescribed spatial weight.
The recurrence uses its exact logarithmic gradient and preserves the
scale bound uniformly for all radii at least one. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Newtonian

theorem norm_conjugatingWeight_reciprocal_le_one {a : ℝ} (ha : 0 ≤ a) (R : ℝ) (x : Space) :
    ‖(conjugatingWeight a R x)⁻¹‖ ≤ 1 := by
  rw [← conjugatingWeight_neg_eq_inv,Real.norm_of_nonneg (conjugatingWeight_pos (-a) R x).le]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)

theorem norm_orderedDerivative_conjugatingWeight_reciprocal_le
    {a R : ℝ} (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (n : ℕ) (I : List (Fin 3)) (hI : I.length ≤ n) (x : Space) :
    ‖orderedDerivative (I.map axis) (fun y => (conjugatingWeight a R y)⁻¹) x‖ ≤
      (2:ℝ)^(4*(n+1)^3) :=
  (norm_orderedDerivative_conjugatingWeight_reciprocal_relative_le ha ha' hR n I hI x).trans
    (mul_le_of_le_one_right (by positivity) (norm_conjugatingWeight_reciprocal_le_one ha R x))

end ChaplyginBlowup.Acoustic
