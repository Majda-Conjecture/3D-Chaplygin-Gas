import ChaplyginBlowup.GeneralProfilePhaseSobolevGraphs

/-! Pay the fixed Sobolev offset in
`eq:round7-residual-allorder-before-gate`. The state and already
normalized residual share one exponent and one geometric budget. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

/-- Shift the joint scaled graph estimates by the fixed regularity
offset. This keeps one factorial square and preserves zero exponent. -/
theorem joint_phaseGraphBudget_of_order_bounds
    {U V : ℕ → Type*} [∀ j, Norm (U j)] [∀ j, Norm (V j)]
    (u : ∀ j, U j) (v : ∀ j, V j) (b : ℕ)
    {A R C : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (h : ∀ j, ‖u j‖+‖v j‖ ≤ C*(2:ℝ)^j*weight j A R) :
    let A' := (2:ℝ)^15*A
    let X := max (8*R) (C*(8*R)^b*(b.factorial:ℝ)^2*Real.exp (A'*(b:ℝ)^16))
    1 ≤ X ∧ ∀ n, ‖u (b+n)‖+‖v (b+n)‖ ≤
      X^(n+1)*(n.factorial:ℝ)^2*Real.exp (A'*(n:ℝ)^16) := by
  intro A' X
  let Y := 8*R
  let K := C*Y^b*(b.factorial:ℝ)^2*Real.exp (A'*(b:ℝ)^16)
  have hY : 1 ≤ Y := by dsimp only [Y]; linarith
  have hX : 1 ≤ X := hY.trans (le_max_left _ _)
  refine ⟨hX,fun n => (h (b+n)).trans ?_⟩
  have hExp : Real.exp (A*((b+n:ℕ):ℝ)^16) ≤
      Real.exp (A'*(b:ℝ)^16)*Real.exp (A'*(n:ℝ)^16) := by
    rw [← Real.exp_add,Nat.cast_add]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ A*((2:ℝ)^15*((b:ℝ)^16+(n:ℝ)^16)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        simpa only [show 16-1 = 15 by decide] using add_pow_le
          (Nat.cast_nonneg b : (0:ℝ) ≤ b) (Nat.cast_nonneg n : (0:ℝ) ≤ n) 16
      _ = _ := by dsimp only [A']; ring
  have hBase := gevrey_radius_shift n b hR
  rw [Nat.add_comm n b] at hBase
  simp only [weight,zero_mul,Real.exp_zero,mul_one] at hBase
  have hg : C*(2:ℝ)^(b+n)*(R^(b+n)*(((b+n).factorial:ℝ)^2)) ≤
      C*Y^b*(b.factorial:ℝ)^2*Y^n*(n.factorial:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left hBase (by positivity)).trans_eq ?_
    dsimp only [Y]
    rw [show 8*R = 2*(4*R) by ring]
    simp only [pow_add,mul_pow]
    ring
  calc
    _ = (C*(2:ℝ)^(b+n)*(R^(b+n)*(((b+n).factorial:ℝ)^2)))*
        Real.exp (A*((b+n:ℕ):ℝ)^16) := by simp only [weight,mul_assoc]
    _ ≤ (C*Y^b*(b.factorial:ℝ)^2*Y^n*(n.factorial:ℝ)^2)*
        (Real.exp (A'*(b:ℝ)^16)*Real.exp (A'*(n:ℝ)^16)) :=
      mul_le_mul hg hExp (Real.exp_nonneg _) (by positivity)
    _ = (K*Y^n)*(n.factorial:ℝ)^2*Real.exp (A'*(n:ℝ)^16) := by dsimp only [K]; ring
    _ ≤ _ := by
      have hK : K*Y^n ≤ X^(n+1) := by
        rw [pow_succ' X n]
        exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (zero_le_one.trans hY) (le_max_left _ _) _)
          (by positivity) (zero_le_one.trans hX)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (sq_nonneg _)) (Real.exp_nonneg _)

end ChaplyginBlowup.Acoustic
