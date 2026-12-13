import ChaplyginBlowup.SymmetricSlabScaleError

/-! A finite pair of spatial derivative budgets controls the scale
difference of two approximations on the same physical solution. -/

noncomputable section

open Set Finset Filter MeasureTheory

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 8400000 in
theorem exists_regularised_scale_budget {T : ℝ} (S : SymmetricSlabCoefficients T K)
    (B : ℝ → Fin 3 → L² →L[ℝ] L²) (F : List Space → ℝ → L²)
    (hB : ∀ t ∈ Icc 0 T, ∀ j, ∀ {w v : L²}, IsSpatialWeakDerivative (axis j) w v →
      IsSpatialWeakDerivative (axis j) (S.lower t w) (S.lower t v+B t j w))
    (hF : ∀ t ∈ Icc 0 T, ∀ j, IsSpatialWeakDerivative (axis j) (F [] t) (F [axis j] t))
    (V : ℕ → List Space → ℝ → L²)
    (hV : ∀ n t, t ∈ Icc 0 T → ∀ l j, IsSpatialWeakDerivative (axis j) (V n l t) (V n (axis j::l) t))
    {B₁ D₀ D₁ D₂ G₁ : ℝ}
    (hB₁ : 0 ≤ B₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hG₁ : 0 ≤ G₁)
    (hBN : ∀ t ∈ Icc 0 T, ∀ j, ‖B t j‖ ≤ B₁)
    (hN₀ : ∀ n t, t ∈ Icc 0 T → ‖V n [] t‖ ≤ D₀)
    (hN₁ : ∀ n t, t ∈ Icc 0 T → ∀ i, ‖V n [axis i] t‖ ≤ D₁)
    (hN₂ : ∀ n t, t ∈ Icc 0 T → ∀ i j, ‖V n [axis j,axis i] t‖ ≤ D₂)
    (hFn : ∀ t ∈ Icc 0 T, ∀ j, ‖F [axis j] t‖ ≤ G₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n k t, t ∈ Icc 0 T →
      ‖(S.regularised ⊤ n t (V k [] t)+spatialMollifier n (F [] t))-
        ((∑ i, S.principalOperator t i (V k [axis i] t))+S.lower t (V k [] t)+F [] t)‖ ≤
        smoothingRadius n*C := by
  let A (i : Fin 3) := |S.principalBound i|
  let D (i j : Fin 3) := S.derivativeBound i*‖axis j‖
  let C := (∑ i, (A i*(∑ _j : Fin 3, D₂) + ∑ j, (A i*D₂+D i j*D₁))) +
    (S.lowerBound*(∑ _j : Fin 3, D₁) + ∑ _j : Fin 3, (S.lowerBound*D₁+B₁*D₀)) + ∑ _j : Fin 3, G₁
  have hD (i j : Fin 3) : 0 ≤ D i j := mul_nonneg (S.derivativeBoundNonneg _) (norm_nonneg _)
  have hA (i : Fin 3) : 0 ≤ A i := abs_nonneg _
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun i _ => add_nonneg
        (mul_nonneg (hA i) (Finset.sum_nonneg fun _ _ => hD₂))
        (Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (hA i) hD₂) (mul_nonneg (hD i j) hD₁)))
      (add_nonneg (mul_nonneg S.lowerBoundNonneg (Finset.sum_nonneg fun _ _ => hD₁))
        (Finset.sum_nonneg fun _ _ => add_nonneg (mul_nonneg S.lowerBoundNonneg hD₁) (mul_nonneg hB₁ hD₀))))
      (Finset.sum_nonneg fun _ _ => hG₁)
  refine ⟨C,hC,?_⟩
  intro n k t ht
  let u := V k [] t
  let du (i : Fin 3) := V k [axis i] t
  let dd (i j : Fin 3) := V k [axis j,axis i] t
  let g (j : Fin 3) := S.lower t (du j)+B t j u
  let f := F [] t
  let P := (∑ i, S.principalOperator t i (du i))+S.lower t u+f
  let R (l : ℕ) := S.regularised ⊤ l t u+spatialMollifier l f
  have hPrincipal (i : Fin 3) : ‖S.principalOperator t i‖ ≤ A i :=
    (S.principalNorm t ht i).trans (le_abs_self _)
  have hDerive (i j : Fin 3) :
      ‖spatialCoefficientL2 (memLp_spatialCoefficientDerivative (S.principalSpatial t ht i)
        (S.principalDerivativeNorm t ht i) (axis j))‖ ≤ D i j :=
    spatialCoefficientL2_norm_le _ (hD i j) (Eventually.of_forall fun x =>
      (((fderiv ℝ (S.principal t i) x).le_opNorm (axis j))).trans
      (mul_le_mul_of_nonneg_right (S.principalDerivativeNorm t ht i x) (norm_nonneg _)))
  change ‖R n-P‖ ≤ _
  apply (S.regularised_scale_error ht n u f du (fun j => F [axis j] t) dd g
      (fun j => hV k t ht [] j) (fun i j => hV k t ht [axis i] j) (hF t ht)
      (fun j => hB t ht j (hV k t ht [] j))).trans
  apply mul_le_mul_of_nonneg_left _ (smoothingRadius_pos n).le
  apply add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun j _ => hFn t ht j)
  · apply Finset.sum_le_sum
    intro i _
    apply add_le_add
    · exact mul_le_mul (hPrincipal i) (Finset.sum_le_sum fun j _ => hN₂ k t ht i j)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hA i)
    · apply Finset.sum_le_sum
      intro j _
      apply (norm_add_le _ _).trans
      apply add_le_add
      · exact ((S.principalOperator t i).le_opNorm _).trans
          (mul_le_mul (hPrincipal i) (hN₂ k t ht i j) (norm_nonneg _) (hA i))
      · exact ((spatialCoefficientL2 (memLp_spatialCoefficientDerivative (S.principalSpatial t ht i)
          (S.principalDerivativeNorm t ht i) (axis j))).le_opNorm _).trans
          (mul_le_mul (hDerive i j) (hN₁ k t ht i) (norm_nonneg _) (hD i j))
  · apply add_le_add
    · exact mul_le_mul (S.lowerNorm t ht) (Finset.sum_le_sum fun j _ => hN₁ k t ht j)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) S.lowerBoundNonneg
    · apply Finset.sum_le_sum
      intro j _
      apply (norm_add_le _ _).trans
      exact add_le_add (((S.lower t).le_opNorm _).trans
        (mul_le_mul (S.lowerNorm t ht) (hN₁ k t ht j) (norm_nonneg _) S.lowerBoundNonneg))
        (((B t j).le_opNorm _).trans (mul_le_mul (hBN t ht j) (hN₀ k t ht) (norm_nonneg _) hB₁))

end ChaplyginBlowup.SymmetricSlabCoefficients
