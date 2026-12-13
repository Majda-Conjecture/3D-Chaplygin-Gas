import ChaplyginBlowup.SymmetricSlabMollifiedJets
import ChaplyginBlowup.SpatialMollifierError

/-! A bound for removing the two smoothing operators from the actual
regularized equation. Only two spatial derivatives of the input are used. -/

noncomputable section

open Set Finset ContinuousLinearMap

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

theorem spatialMollifier_double_coefficient_error (n : ℕ) (A : L² →L[ℝ] L²)
    (u : L²) (du dv : Fin 3 → L²)
    (hu : ∀ i, IsSpatialWeakDerivative (axis i) u (du i))
    (hv : ∀ i, IsSpatialWeakDerivative (axis i) (A u) (dv i)) :
    ‖spatialMollifier n (A (spatialMollifier n u)) - A u‖ ≤
      smoothingRadius n * (‖A‖*(∑ i, ‖du i‖) + ∑ i, ‖dv i‖) := by
  let J := spatialMollifier (K := K) n
  have hSplit : J (A (J u)) - A u = J (A (J u - u)) + (J (A u)-A u) := by
    rw [map_sub,map_sub]
    abel
  have hTerm : ‖J (A (J u-u))‖ ≤ ‖A‖*(smoothingRadius n*∑ i, ‖du i‖) :=
    (spatialMollifier_norm_apply_le n _).trans (((A.le_opNorm _)).trans
      (mul_le_mul_of_nonneg_left (spatialMollifier_error_le n u du hu) (norm_nonneg A)))
  change ‖J (A (J u)) - A u‖ ≤ _
  rw [hSplit]
  exact ((norm_add_le _ _).trans (add_le_add hTerm (spatialMollifier_error_le n (A u) dv hv))).trans_eq (by ring)

set_option maxHeartbeats 5700000 in
theorem SymmetricSlabCoefficients.regularised_scale_error {T t : ℝ}
    (S : SymmetricSlabCoefficients T K) (ht : t ∈ Icc 0 T) (n : ℕ)
    (u F : L²) (du dF : Fin 3 → L²) (dd : Fin 3 → Fin 3 → L²)
    (g : Fin 3 → L²)
    (hu : ∀ i, IsSpatialWeakDerivative (axis i) u (du i))
    (hdu : ∀ i j, IsSpatialWeakDerivative (axis j) (du i) (dd i j))
    (hF : ∀ i, IsSpatialWeakDerivative (axis i) F (dF i))
    (hg : ∀ i, IsSpatialWeakDerivative (axis i) (S.lower t u) (g i)) :
    let A (i : Fin 3) := S.principalOperator t i
    let V (i j : Fin 3) :=
      A i (dd i j) + spatialCoefficientL2
        (memLp_spatialCoefficientDerivative (S.principalSpatial t ht i)
          (S.principalDerivativeNorm t ht i) (axis j)) (du i)
    let P := (∑ i, A i (du i)) + S.lower t u + F
    ‖S.regularised ⊤ n t u + spatialMollifier n F - P‖ ≤ smoothingRadius n *
      ((∑ i, (‖A i‖*(∑ j, ‖dd i j‖) + ∑ j, ‖V i j‖)) +
        (‖S.lower t‖*(∑ j, ‖du j‖) + ∑ j, ‖g j‖) + ∑ j, ‖dF j‖) := by
  intro A V P
  let J := spatialMollifier (K := K) n
  have hA (i j : Fin 3) : IsSpatialWeakDerivative (axis j) (A i (du i)) (V i j) :=
    (hdu i j).coefficient (S.principalMemLp t i) (S.principalSpatial t ht i)
      (S.derivativeBoundNonneg i) (S.principalDerivativeNorm t ht i)
  let G (i : Fin 3) := J (A i (J (du i))) - A i (du i)
  let H := J (S.lower t (J u)) - S.lower t u
  let E := J F-F
  have hEq : S.regularised ⊤ n t u + J F - P = (∑ i, G i)+H+E := by
    rw [S.regularised_top_apply]
    simp only [show spatialMollifier n = J from rfl, map_add, map_sum, P, H, E, G, Finset.sum_sub_distrib]
    have hTerm (i : Fin 3) : spatialMollifierDerivative n (axis i) u = J (du i) :=
      spatialMollifierDerivative_eq_of_weakDerivative n (hu i)
    simp only [hTerm,A]
    abel
  have hG := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    spatialMollifier_double_coefficient_error n (A i) (du i) (dd i) (V i) (hdu i) (hA i)
  have hH := spatialMollifier_double_coefficient_error n (S.lower t) u du g hu hg
  have hE := spatialMollifier_error_le n F dF hF
  change ‖S.regularised ⊤ n t u + J F - P‖ ≤ _
  rw [hEq]
  calc
    _ ≤ ‖(∑ i, G i)+H‖+‖E‖ := norm_add_le _ _
    _ ≤ (∑ i, ‖G i‖)+‖H‖+‖E‖ :=
      add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)) le_rfl
    _ ≤ _ := by
      simpa only [G,H,E,J,mul_add,Finset.mul_sum,mul_assoc] using add_le_add (add_le_add hG hH) hE

end ChaplyginBlowup
