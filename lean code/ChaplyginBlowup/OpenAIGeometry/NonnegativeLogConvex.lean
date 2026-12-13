/- From OpenAI, NavierStokesAndEuler, Euler/NonnegativeLogConvex.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Products of intermediate entries of a nonnegative log-convex
sequence are bounded by the corresponding endpoint product. The
Chaplygin application only needs the finite sequence through the
currently available Sobolev order. The proof also covers zero entries
and uses no logarithm or division. -/

namespace EulerNonnegativeLogConvex

variable (N : ℕ) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n)
  (hc : ∀ n, n+2 ≤ N → (x (n+1))^2 ≤ x n*x (n+2))

include hx hc

theorem cross (a d : ℕ) (hN : a+d+1 ≤ N) : x (a+1)*x (a+d) ≤ x a*x (a+d+1) := by
  induction d with
  | zero => simp only [Nat.add_zero]; exact le_of_eq (mul_comm _ _)
  | succ d ih =>
    have hStep := hc (a+d) (by omega)
    by_cases hz : x (a+d)=0
    · have hz' : x (a+d+1)=0 := by
        have h := hStep
        rw [hz,zero_mul] at h
        nlinarith [hx (a+d+1)]
      simpa only [Nat.add_succ,hz',mul_zero] using
        mul_nonneg (hx a) (hx (a+d+2))
    · have hp : 0 < x (a+d) := lt_of_le_of_ne (hx (a+d)) (Ne.symm hz)
      apply (mul_le_mul_iff_right₀ hp).mp
      calc
        x (a+d)*(x (a+1)*x (a+d.succ)) =
            (x (a+1)*x (a+d))*x (a+d+1) := by simp only [Nat.add_succ]; ring
        _ ≤ (x a*x (a+d+1))*x (a+d+1) :=
          mul_le_mul_of_nonneg_right (ih (by omega)) (hx _)
        _ = x a*(x (a+d+1))^2 := by ring
        _ ≤ x a*(x (a+d)*x (a+d+2)) := mul_le_mul_of_nonneg_left hStep (hx a)
        _ = x (a+d)*(x a*x (a+d.succ+1)) := by simp only [Nat.add_succ]; ring

theorem pair (a k d : ℕ) (hN : a+2*k+d ≤ N) :
    x (a+k)*x (a+k+d) ≤ x a*x (a+2*k+d) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    have h := cross N x hx hc (a+k) (d+1) (by omega)
    have hh := ih (d+2) (by omega)
    convert h.trans hh using 1 <;> congr 2 <;> omega

theorem between (s a b : ℕ) (hsa : s ≤ a) (hab : a ≤ b) (hN : a+b-s ≤ N) :
    x a*x b ≤ x s*x (a+b-s) := by
  have h := pair N x hx hc s (a-s) (b-a) (by omega)
  convert h using 1 <;> congr 2 <;> omega

end EulerNonnegativeLogConvex
