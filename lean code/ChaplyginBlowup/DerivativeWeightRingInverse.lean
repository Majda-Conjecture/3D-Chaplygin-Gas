import ChaplyginBlowup.DerivativeWeightComposition
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! An all-order bound for the inverse of an actual family of units.
The cap on the inverse at order zero controls all positive orders
through the geometric series and the derivative-weight composition. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.DerivativeWeight

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [NormOneClass D]

private theorem norm_iteratedFDeriv_geometric_inverse_le (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y : D => Ring.inverse (1-y)) 0‖ ≤ (n.factorial:ℝ) := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Nat.cast_nonneg _)
  intro v
  let p := formalMultilinearSeries_geometric ℝ D
  have hSeries := (hasFPowerSeriesOnBall_inverse_one_sub ℝ D).iteratedFDeriv_eq_sum_of_completeSpace v
  rw [hSeries]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n (v ∘ σ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro σ _
      have hp : ‖p n‖ = 1 := formalMultilinearSeries_geometric_apply_norm ℝ D n
      have hProd : (∏ i, ‖(v ∘ σ) i‖) = ∏ i, ‖v i‖ :=
        Equiv.prod_comp σ (fun i => ‖v i‖)
      simpa only [hp,hProd,one_mul] using (p n).le_opNorm (v ∘ σ)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

set_option maxHeartbeats 12000000 in
/-- The fixed low-order inverse bound (M) enters both the prefactor
and the interaction with the derivative class of the original family. -/
theorem norm_iteratedFDerivWithin_ringInverse_le_weight
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {x : X} (hx : x ∈ s) (hs : UniqueDiffOn ℝ s)
    {f : X → D} (hf : ContDiffOn ℝ ∞ f s) (hUnit : ∀ y ∈ s, IsUnit (f y))
    {A H R M : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hInv : ‖Ring.inverse (f x)‖ ≤ M)
    (hF : ∀ n, 0 < n → ‖iteratedFDerivWithin ℝ n f s x‖ ≤ H*weight n A R)
    (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (Ring.inverse ∘ f) s x‖ ≤
      M*weight n A (R*(M*H+2)*Real.exp A) := by
  let U := Ring.inverse (f x)
  let L : D →L[ℝ] D := (ContinuousLinearMap.mul ℝ D) U
  let B : D →L[ℝ] D := (ContinuousLinearMap.mul ℝ D).flip U
  let h (y : X) := 1-L (f y)
  let g (y : D) := Ring.inverse (1-y)
  let t : Set D := {y | IsUnit (1-y)}
  have hM := (norm_nonneg U).trans hInv
  have hL : ‖L‖ ≤ M := opNorm_le_bound _ hM fun a =>
    (norm_mul_le U a).trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg a))
  have hB : ‖B‖ ≤ M := opNorm_le_bound _ hM fun a =>
    (norm_mul_le a U).trans (by rw [mul_comm ‖a‖]; exact mul_le_mul_of_nonneg_right hInv (norm_nonneg a))
  have hT : IsOpen t := Units.isOpen.preimage (continuous_const.sub continuous_id)
  have hG : ContDiffOn ℝ ∞ g t := by
    intro y hy
    obtain ⟨u,hu⟩ : IsUnit (1-y) := hy
    have hInv₀ : ContDiffAt ℝ ∞ (Ring.inverse : D → D) (1-y) := hu ▸ contDiffAt_ringInverse ℝ u
    exact (hInv₀.comp y (contDiff_const.sub contDiff_id).contDiffAt).contDiffWithinAt
  have hMap : MapsTo h s t := by
    intro y hy
    change IsUnit (1-(1-U*f y))
    rw [sub_sub_cancel]
    exact (hUnit x hx).ringInverse.mul (hUnit y hy)
  have h0 : h x = 0 := by
    change 1-U*f x = 0
    rw [Ring.inverse_mul_cancel _ (hUnit x hx),sub_self]
  have hSmooth : ContDiffOn ℝ ∞ h s := contDiffOn_const.sub (L.contDiff.comp_contDiffOn hf)
  have hgSmooth : ContDiffOn ℝ ∞ (g ∘ h) s := hG.comp hSmooth hMap
  have hOuter (j : ℕ) :
      ‖iteratedFDerivWithin ℝ j g t (h x)‖ ≤ 1*weight j A 1 := by
    rw [h0,iteratedFDerivWithin_eq_iteratedFDeriv hT.uniqueDiffOn
      (((hG 0 (h0 ▸ hMap hx)).contDiffAt (hT.mem_nhds (h0 ▸ hMap hx))).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) (h0 ▸ hMap hx)]
    apply (norm_iteratedFDeriv_geometric_inverse_le j).trans
    have hFact : (1:ℝ) ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
    rw [weight,one_pow,one_mul,one_mul]
    have hsquare : (j.factorial:ℝ) ≤ (j.factorial:ℝ)^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hFact
    exact hsquare.trans (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by positivity)))
  have hInner (j : ℕ) (hj : 0 < j) :
      ‖iteratedFDerivWithin ℝ j h s x‖ ≤ (M*H)*weight j A R := by
    have hLcomp := (L.contDiff.comp_contDiffOn hf) x hx
    rw [show h = (fun _ => (1:D)) - (L ∘ f) from rfl,
      iteratedFDerivWithin_sub_apply contDiffWithinAt_const
        (hLcomp.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) hs hx,
      iteratedFDerivWithin_const_of_ne hj.ne',Pi.zero_apply,zero_sub,norm_neg]
    have hJet := L.norm_iteratedFDerivWithin_comp_left (n := j) (hf x hx) hs hx
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    exact hJet.trans ((mul_le_mul hL (hF j hj) (norm_nonneg _) hM).trans_eq (mul_assoc _ _ _).symm)
  have hComp := norm_iteratedFDerivWithin_comp_le_weight hx hs hT.uniqueDiffOn hMap hSmooth hG
    hA zero_le_one (mul_nonneg hM hH) hR zero_le_one hOuter hInner n
  have hEq : EqOn (B ∘ g ∘ h) (Ring.inverse ∘ f) s := by
    intro y hy
    change Ring.inverse (1-(1-U*f y))*U = Ring.inverse (f y)
    rw [sub_sub_cancel,Ring.inverse_mul (Or.inl (hUnit x hx).ringInverse),mul_assoc]
    have hU : Ring.inverse U * U = 1 := Ring.inverse_mul_cancel _ (hUnit x hx).ringInverse
    rw [hU,mul_one]
  rw [← iteratedFDerivWithin_congr hEq hx n]
  have hJet := B.norm_iteratedFDerivWithin_comp_left (n := n) (hgSmooth x hx) hs hx
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  exact hJet.trans (mul_le_mul hB (by simpa only [mul_one,one_mul] using hComp) (norm_nonneg _) hM)

end ChaplyginBlowup.DerivativeWeight
