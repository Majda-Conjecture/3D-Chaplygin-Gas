import ChaplyginBlowup.SeedNormalUniformBounds
import ChaplyginBlowup.SeedPhaseGraphGevreyTwo
import ChaplyginBlowup.OrderedSpatialMultiplication

/-! Read the positive spatial jets of the graph from the actual
transported normal. The phase itself may grow at spatial infinity. -/

noncomputable section

open Set InnerProductSpace
open scoped ContDiff
open ChaplyginBlowup.DerivativeWeight

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 7500000 in
theorem seedPhaseGraph_positiveJets_of_normal {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    {φ : Space → ℝ} {m : Space → Space} (hφ : ContDiff ℝ ∞ φ) (hm : ContDiff ℝ ∞ m)
    (hNormal : ∀ x, m x = gradient φ x) (hBud : SpatialGevreySup m A R) :
    let J := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
    ∀ n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n (fun y => (y,φ y)) x‖ ≤
      (1+‖J‖*A)*weight n 0 (1+3*R) := by
  intro J n hn x
  have hJF : J ∘ m = fderiv ℝ φ := by
    funext y
    change J (m y) = _
    rw [hNormal y]
    exact toDual_gradient
  have hJB := hBud.postcomp hm J
  rw [hJF] at hJB
  have hJ := norm_iteratedFDeriv_le_of_spatialGevrey_bound (hφ.fderiv_right (m := ∞) (by simp)) hJB
  have hr₁ : 1 ≤ 1+3*R := by linarith only [hR]
  have hD₀ : 0 ≤ ‖J‖*A := mul_nonneg (norm_nonneg J) hA
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hw : 1 ≤ weight (k+1) 0 (1+3*R) := by
    simp only [weight,zero_mul,Real.exp_zero,mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr₁)
      (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (k+1)))
  change ‖iteratedFDeriv ℝ (k+1) (fun y => ((id : Space → Space) y,φ y)) x‖ ≤ _
  rw [iteratedFDeriv_prodMk (contDiff_id (𝕜 := ℝ) (E := Space)).contDiffAt hφ.contDiffAt
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl (k+1)), ContinuousMultilinearMap.opNorm_prod]
  apply max_le
  · have hId : ‖iteratedFDeriv ℝ (k+1) (id : Space → Space) x‖ ≤ 1 := by
      cases k with
      | zero => simp
      | succ k =>
        rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (id : Space → Space) = fun _ => ContinuousLinearMap.id ℝ Space from
          funext (fun _ => fderiv_id),iteratedFDeriv_succ_const]
        simp
    exact hId.trans (one_le_mul_of_one_le_of_one_le (by linarith only [hD₀]) hw)
  · rw [← norm_iteratedFDeriv_fderiv]
    have hPow := (pow_le_pow_left₀ (show 0 ≤ 3*R by positivity)
      (show 3*R ≤ 1+3*R by linarith) k).trans (pow_le_pow_right₀ hr₁ (Nat.le_succ k))
    have hFact : (k.factorial:ℝ)^2 ≤ ((k+1).factorial:ℝ)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le (Nat.le_succ k)) 2
    simp only [weight,zero_mul,Real.exp_zero,mul_one]
    refine (hJ k x).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul (by linarith only [hD₀]) hPow (by positivity) (by positivity))
      hFact (sq_nonneg _) (by positivity)

end ChaplyginBlowup.Seed
