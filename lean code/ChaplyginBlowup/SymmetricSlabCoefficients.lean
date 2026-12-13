import ChaplyginBlowup.SymmetricSpatialRegularisationAdjoint

/-! Bounded principal and lower-order operators for a one-sided Cauchy problem. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

instance completeSpace_topSpatialL2 : CompleteSpace (⊤ : Submodule ℝ L²) :=
  (show IsClosed ((⊤ : Submodule ℝ L²) : Set L²) by simp).isComplete.completeSpace_coe

structure SymmetricSlabCoefficients (T : ℝ) (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  principal : ℝ → Fin 3 → Space → K →L[ℝ] K
  principalMemLp : ∀ t i, MemLp (principal t i) ∞ (volume : Measure Space)
  principalContinuous : ∀ i, ContinuousOn (fun t => spatialCoefficientL2 (principalMemLp t i)) (Icc 0 T)
  principalSpatial : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ 1 (principal t i)
  principalSymmetric : ∀ t ∈ Icc 0 T, ∀ i x u v, ⟪u,principal t i x v⟫ = ⟪principal t i x u,v⟫
  principalBound : Fin 3 → ℝ
  principalNorm : ∀ t ∈ Icc 0 T, ∀ i, ‖spatialCoefficientL2 (principalMemLp t i)‖ ≤ principalBound i
  derivativeBound : Fin 3 → ℝ
  derivativeBoundNonneg : ∀ i, 0 ≤ derivativeBound i
  principalDerivativeNorm : ∀ t ∈ Icc 0 T, ∀ i x, ‖fderiv ℝ (principal t i) x‖ ≤ derivativeBound i
  lower : ℝ → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K
  lowerContinuous : ContinuousOn lower (Icc 0 T)
  lowerBound : ℝ
  lowerBoundNonneg : 0 ≤ lowerBound
  lowerNorm : ∀ t ∈ Icc 0 T, ‖lower t‖ ≤ lowerBound

namespace SymmetricSlabCoefficients

variable {T : ℝ}

def energyGrowth (S : SymmetricSlabCoefficients T K) : ℝ :=
  (∑ i, S.derivativeBound i * ‖axis i‖ / 2) + S.lowerBound

omit [CompleteSpace K] in
theorem energyGrowth_nonneg (S : SymmetricSlabCoefficients T K) : 0 ≤ S.energyGrowth :=
  add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg
    (mul_nonneg (S.derivativeBoundNonneg i) (norm_nonneg _)) (by norm_num)) S.lowerBoundNonneg

def principalOperator (S : SymmetricSlabCoefficients T K) (t : ℝ) (i : Fin 3) : L² →L[ℝ] L² :=
  spatialCoefficientL2 (S.principalMemLp t i)

def differentiatedPrincipal (S : SymmetricSlabCoefficients T K) (t : ℝ)
    (ht : t ∈ Icc 0 T) (i : Fin 3) : L² →L[ℝ] L² :=
  spatialCoefficientL2 (memLp_spatialCoefficientDerivative (S.principalSpatial t ht i)
    (S.principalDerivativeNorm t ht i) (axis i))

def onSobolevTest (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²) [CompleteSpace W]
    (t : ℝ) (φ : L²) (gradφ : Fin 3 → L²) : L² :=
  if ht : t ∈ Icc 0 T then
    W.starProjection (-(∑ i, (S.principalOperator t i (gradφ i) + S.differentiatedPrincipal t ht i φ)) +
      (S.lower t).adjoint φ)
  else 0

def regularised (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²) [CompleteSpace W]
    (n : ℕ) (t : ℝ) : L² →L[ℝ] L² :=
  spatialRegularisedGenerator n W (S.principalOperator t) (S.lower t)

theorem regularised_continuousOn (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²)
    [CompleteSpace W] (n : ℕ) : ContinuousOn (S.regularised W n) (Icc 0 T) :=
  spatialRegularisedGenerator_continuousOn n W S.principalOperator S.lower
    S.principalContinuous S.lowerContinuous

theorem tendsto_regularisedAdjoint (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²)
    [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    {t : ℝ} (ht : t ∈ Icc 0 T) {φ : L²} (hφ : φ ∈ W) (dφ : Fin 3 → L²)
    (hd : ∀ i, IsSpatialWeakDerivative (axis i) φ (dφ i)) :
    Filter.Tendsto (fun n => (S.regularised W n t).adjoint φ) Filter.atTop
      (𝓝 (S.onSobolevTest W t φ dφ)) := by
  simp only [onSobolevTest,dif_pos ht,regularised,principalOperator,differentiatedPrincipal]
  exact tendsto_spatialRegularisedGenerator_adjoint W hW (S.principalMemLp t) (S.principalSpatial t ht)
    S.derivativeBoundNonneg (S.principalDerivativeNorm t ht)
    (fun i => Filter.Eventually.of_forall (S.principalSymmetric t ht i)) (S.lower t) hφ dφ hd

theorem regularisedAdjoint_norm_le (S : SymmetricSlabCoefficients T K)
    (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) {φ : L²} (hφ : φ ∈ W) (dφ : Fin 3 → L²)
    (hd : ∀ i, IsSpatialWeakDerivative (axis i) φ (dφ i)) :
    ‖(S.regularised W n t).adjoint φ‖ ≤
      (∑ i, (S.principalBound i * ‖dφ i‖ + (S.derivativeBound i * ‖axis i‖) * ‖φ‖)) +
        S.lowerBound * ‖φ‖ :=
  spatialRegularisedGenerator_adjoint_norm_le n W hW (S.principalMemLp t) (S.principalSpatial t ht)
    S.derivativeBoundNonneg (S.principalDerivativeNorm t ht)
    (fun i => Filter.Eventually.of_forall (S.principalSymmetric t ht i)) (S.lower t)
    (S.lowerNorm t ht) (S.principalNorm t ht) hφ dφ hd

end SymmetricSlabCoefficients

end ChaplyginBlowup
