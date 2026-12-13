import ChaplyginBlowup.ProfileTotalJetTimeFactors

/-! The repeated exponent and radius changes in the time recurrences of
Proposition 5.3, with upper bounds before choosing the new frequency. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

private theorem profileExponentRec_eq (A θ : ℝ) (j : ℕ) :
    1+Nat.rec A (fun _ s => s+θ*(1+s)) j = (1+A)*(1+θ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    change 1+(Nat.rec (motive := fun _ => ℝ) A (fun _ s => s+θ*(1+s)) j+
      θ*(1+Nat.rec (motive := fun _ => ℝ) A (fun _ s => s+θ*(1+s)) j)) = _
    calc
      _ = (1+Nat.rec A (fun _ s => s+θ*(1+s)) j)*(1+θ) := by ring
      _ = _ := by rw [ih,pow_succ,mul_assoc]

private theorem profileExponentRec_ge (A θ : ℝ) (hA : 0 ≤ A) (hθ : 0 ≤ θ) (j : ℕ) :
    A ≤ Nat.rec A (fun _ s => s+θ*(1+s)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change A ≤ Nat.rec (motive := fun _ => ℝ) A (fun _ s => s+θ*(1+s)) j+
      θ*(1+Nat.rec (motive := fun _ => ℝ) A (fun _ s => s+θ*(1+s)) j)
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg hθ (by linarith only [hA,ih])))

/-- The two actual rounds of shifted exponents in the transverse estimate
are bounded by a linear factor in the retained time grade. -/
theorem transverseProfileExponentSum_le {A θ : ℝ} {N q : ℕ}
    (hA : 0 ≤ A) (hθ : 0 ≤ θ) (hq : q ≤ N) (hStep : (2*((N:ℝ)+1))*θ ≤ 1) :
    let A₀ := A+θ*(1+A)
    let Aforce := Nat.rec A₀ (fun _ s => s+θ*(1+s)) q
    let Atrans := max A₀ Aforce
    let At : ℕ → ℝ := Nat.rec Atrans (fun _ s => s+θ*(1+s))
    1+∑ j ∈ range (N+1), At j ≤ ((N:ℝ)+1)*((1+A)*Real.exp 1) := by
  intro A₀ Aforce Atrans At
  have hA₀ : 0 ≤ A₀ := add_nonneg hA (mul_nonneg hθ (by positivity))
  have hTrans : Atrans = Aforce := max_eq_right (profileExponentRec_ge A₀ θ hA₀ hθ q)
  have hAt (j : ℕ) (hj : j ∈ range (N+1)) : 1+At j ≤ (1+A)*Real.exp 1 := by
    have hq' : (q:ℝ) ≤ N := by exact_mod_cast hq
    have hj' : (j:ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hj))
    have hPay : ((q:ℝ)+1+(j:ℝ))*θ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hq',hj']) hθ).trans hStep
    have hEq : 1+At j = (1+A)*(1+θ)^(q+1+j) := by
      change 1+Nat.rec (motive := fun _ => ℝ) Atrans (fun _ s => s+θ*(1+s)) j = _
      rw [profileExponentRec_eq,hTrans]
      change (1+Nat.rec (motive := fun _ => ℝ) A₀ (fun _ s => s+θ*(1+s)) q)*(1+θ)^j = _
      rw [profileExponentRec_eq,pow_add (1+θ) (q+1) j,pow_succ (1+θ) q]
      dsimp only [A₀]
      ring
    rw [hEq]
    apply mul_le_mul_of_nonneg_left _ (by linarith only [hA])
    calc
      (1+θ)^(q+1+j) ≤ Real.exp θ^(q+1+j) :=
        pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp θ]) _
      _ = Real.exp (((q:ℝ)+1+(j:ℝ))*θ) := by
        rw [← Real.exp_nat_mul]
        push_cast
        rfl
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hPay
  have hN : (1:ℝ) ≤ (N:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  calc
    1+∑ j ∈ range (N+1), At j ≤ ((N:ℝ)+1)+∑ j ∈ range (N+1), At j :=
      add_le_add hN le_rfl
    _ = ∑ j ∈ range (N+1), (1+At j) := by simp [sum_add_distrib]
    _ ≤ ∑ _j ∈ range (N+1), (1+A)*Real.exp 1 := sum_le_sum hAt
    _ = _ := by simp [nsmul_eq_mul]

/-- The radius multiplied by eight at each recovery of a time derivative
has a logarithmic cost proportional to the retained time grade. -/
theorem profileTimeRadius_log {r : ℝ} (hr : 0 < r) (j : ℕ) :
    Real.log (Nat.rec r (fun _ s => 8*s) j) = Real.log r+(j:ℝ)*Real.log 8 := by
  have hEq : Nat.rec r (fun _ s => 8*s) j = r*8^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      change 8*Nat.rec (motive := fun _ => ℝ) r (fun _ s => 8*s) j = _
      rw [ih,pow_succ]
      ring
  rw [hEq,Real.log_mul hr.ne' (by positivity : (8:ℝ)^j ≠ 0),Real.log_pow]

/-- The actual time factor used by the Gram and frame recurrences has a
quadratic upper bound on its logarithmic cost. -/
theorem profileTimeFactor_log_le {L : ℝ} (hL : 0 < L) (j : ℕ) :
    Real.log (Ray.profileTimeFactor L j) ≤ (j:ℝ)*Real.log L+2*(j:ℝ)^2 := by
  have hFac : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [Ray.profileTimeFactor, Real.log_mul (pow_ne_zero _ hL.ne') (pow_ne_zero _ hFac.ne'),
    Real.log_pow, Real.log_pow]
  suffices h : Real.log (j.factorial:ℝ) ≤ (j:ℝ)^2 by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))
  by_cases hj : j=0
  · subst j
    simp
  have h : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hPow : (j.factorial:ℝ) ≤ (j:ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
  calc
    Real.log (j.factorial:ℝ) ≤ Real.log ((j:ℝ)^j) := Real.log_le_log hFac hPow
    _ = (j:ℝ)*Real.log (j:ℝ) := by rw [Real.log_pow]
    _ ≤ (j:ℝ)^2 := by
      rw [pow_two]
      apply mul_le_mul_of_nonneg_left _ h.le
      linarith only [Real.log_le_sub_one_of_pos h]

end ChaplyginBlowup.Acoustic
