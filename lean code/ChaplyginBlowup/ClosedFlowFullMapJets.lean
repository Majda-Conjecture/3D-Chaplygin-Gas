import ChaplyginBlowup.Equation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Positive spatial derivatives of the full map come from its bounded
first derivative and the actual displacement estimates at higher orders. -/

noncomputable section

open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 1800000 in
theorem flow_fullMap_spatialJets_of_weightedDisplacement {X : Space → Space} (hX : ContDiff ℝ ∞ X)
    {χ : Space → ℝ} (hχ : ∀ x, 1 ≤ χ x) {C G : ℝ}
    (hFirst : ∀ x, ‖fderiv ℝ X x‖ ≤ Real.exp (C*G*((1:ℝ)+1)^16))
    (hDisp : ∀ (m : ℕ) x, χ x*‖iteratedFDeriv ℝ m (fun y => X y-y) x‖ ≤
      Real.exp (C*G*((m:ℝ)+1)^16)) :
    ∀ m : ℕ, 0 < m → ∀ x, ‖iteratedFDeriv ℝ m X x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16) := by
  rintro (_|m) hm x
  · exact (lt_irrefl 0 hm).elim
  cases m with
  | zero =>
    rw [Nat.zero_add,norm_iteratedFDeriv_one,Nat.cast_one]
    exact hFirst x
  | succ m =>
    let n := m+1+1
    have hid : fderiv ℝ (id : Space → Space) = fun _ => ContinuousLinearMap.id ℝ Space :=
      funext fun _ => fderiv_id
    have hZ : iteratedFDeriv ℝ n (id : Space → Space) x = 0 := by
      apply norm_eq_zero.mp
      dsimp only [n]
      rw [← norm_iteratedFDeriv_fderiv,hid,iteratedFDeriv_succ_const]
      simp only [Pi.zero_apply,norm_zero]
    have hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
    have hXn : ContDiff ℝ n X := hX.of_le hn
    have hIdn : ContDiff ℝ n (id : Space → Space) := contDiff_id
    have hSub := iteratedFDeriv_sub (𝕜 := ℝ) (i := n) (f := X) (g := id) hXn hIdn
    have he : iteratedFDeriv ℝ n (fun y => X y-y) x = iteratedFDeriv ℝ n X x := by
      calc
        _ = iteratedFDeriv ℝ n X x-iteratedFDeriv ℝ n (id : Space → Space) x := congrFun hSub x
        _ = _ := by rw [hZ,sub_zero]
    have h := hDisp n x
    rw [he] at h
    exact (le_mul_of_one_le_left (norm_nonneg _) (hχ x)).trans h

end ChaplyginBlowup.Acoustic
