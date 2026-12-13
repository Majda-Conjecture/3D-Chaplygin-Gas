import ChaplyginBlowup.SymmetricSlabMollifiedJets

/-! Energy of one differentiated regularized trajectory. The estimate
depends on the symmetric coefficients and on the true differentiated
source, independently of the smoothing radius. -/

noncomputable section

open Set Filter InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

theorem regularised_top_quadratic_le {T t : ℝ} (S : SymmetricSlabCoefficients T K)
    (n : ℕ) (ht : t ∈ Icc 0 T) (u : L²) :
    ⟪u,S.regularised ⊤ n t u⟫ ≤ S.energyGrowth*‖u‖^2 :=
  spatialRegularisedGenerator_quadratic_bound n (⊤ : Submodule ℝ L²)
      (fun _ _ => by simp only [Submodule.starProjection_top,ContinuousLinearMap.id_apply])
      (S.principalMemLp t) (S.principalSpatial t ht) S.derivativeBoundNonneg
      (S.principalDerivativeNorm t ht)
      (fun i => Eventually.of_forall (S.principalSymmetric t ht i)) (S.lower t)
      S.lowerBoundNonneg (S.lowerNorm t ht) u

theorem regularised_norm_sq_rate {T t : ℝ} (S : SymmetricSlabCoefficients T K)
    (n : ℕ) (ht : t ∈ Icc 0 T) {u : ℝ → L²} (R : L²)
    (hD : HasDerivAt u (S.regularised ⊤ n t (u t) + spatialMollifier n R) t) :
    let d := 2*⟪u t,S.regularised ⊤ n t (u t) + spatialMollifier n R⟫
    HasDerivAt (fun s => ‖u s‖^2) d t ∧
      d ≤ 2*S.energyGrowth*‖u t‖^2 + 2*‖R‖*Real.sqrt (‖u t‖^2) := by
  intro d
  refine ⟨hD.norm_sq,?_⟩
  have hQ := S.regularised_top_quadratic_le n ht (u t)
  have hM := (real_inner_le_norm (u t) (spatialMollifier n R)).trans
    (mul_le_mul_of_nonneg_left (spatialMollifier_norm_apply_le n R) (norm_nonneg _))
  dsimp only [d]
  rw [inner_add_right,Real.sqrt_sq_eq_abs,abs_norm]
  linarith only [hM,hQ]

end ChaplyginBlowup.SymmetricSlabCoefficients
