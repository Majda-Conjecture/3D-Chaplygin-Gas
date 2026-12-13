import ChaplyginBlowup.SeedPolynomialMixedOrders

/-! A power of the spatial parameter, chosen independently of all derivative
orders, dominates the finite products, sums and maxima of the energy
constants. The endpoint of the parameter range is included. -/
namespace ChaplyginBlowup.Seed

def HasSeedScalePowerBound (f : ℝ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ x ≥ (2:ℝ), |f x| ≤ x^k

namespace HasSeedScalePowerBound

theorem const (c : ℝ) : HasSeedScalePowerBound (fun _ => c) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt |c| (by norm_num : (1:ℝ) < 2)
  exact ⟨k,fun x hx => hk.le.trans (pow_le_pow_left₀ (by norm_num) hx _)⟩

theorem coordinate : HasSeedScalePowerBound (fun x => x) :=
  ⟨1,fun x hx => by rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans hx),pow_one]⟩

theorem add {f g : ℝ → ℝ} (hf : HasSeedScalePowerBound f) (hg : HasSeedScalePowerBound g) :
    HasSeedScalePowerBound (fun x => f x+g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨max p q+1,?_⟩
  intro x hx
  have h₁ := one_le_two.trans hx
  have a := (hp x hx).trans (pow_le_pow_right₀ h₁ (le_max_left p q))
  have b := (hq x hx).trans (pow_le_pow_right₀ h₁ (le_max_right p q))
  rw [pow_succ]
  exact (abs_add_le _ _).trans ((show |f x|+|g x| ≤ x^(max p q)*2 by linarith only [a,b]).trans
    (mul_le_mul_of_nonneg_left hx (pow_nonneg (zero_le_one.trans h₁) _)))

theorem mul {f g : ℝ → ℝ} (hf : HasSeedScalePowerBound f) (hg : HasSeedScalePowerBound g) :
    HasSeedScalePowerBound (fun x => f x*g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p+q,?_⟩
  intro x hx
  rw [abs_mul,pow_add]
  exact mul_le_mul (hp x hx) (hq x hx) (abs_nonneg _) (pow_nonneg (zero_lt_two.trans_le hx).le _)

theorem pow {f : ℝ → ℝ} (hf : HasSeedScalePowerBound f) (n : ℕ) :
    HasSeedScalePowerBound (fun x => f x^n) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p*n,?_⟩
  intro x hx
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (hp x hx) _

theorem max {f g : ℝ → ℝ} (hf : HasSeedScalePowerBound f) (hg : HasSeedScalePowerBound g) :
    HasSeedScalePowerBound (fun x => max (f x) (g x)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨Nat.max p q,?_⟩
  intro x hx
  change |Max.max (f x) (g x)| ≤ x^(Nat.max p q)
  have hx₁ := one_le_two.trans hx
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right h]
    exact (hq x hx).trans (pow_le_pow_right₀ hx₁ (le_max_right p q))
  · rw [max_eq_left h]
    exact (hp x hx).trans (pow_le_pow_right₀ hx₁ (le_max_left p q))

theorem mixed {A B R : ℝ → ℝ} (hA : HasSeedScalePowerBound A) (hB : HasSeedScalePowerBound B)
    (hR : HasSeedScalePowerBound R) : ∃ k : ℕ, ∀ x ≥ (2:ℝ), ∀ n j : ℕ,
    ((|A x| * |B x|^j*(j.factorial:ℝ)^2) * |R x|^n)*(n.factorial:ℝ)^2 ≤
      x^(k*(n+j+1))*((n+j).factorial:ℝ)^2 := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  obtain ⟨r,hr⟩ := hR
  let k := Nat.max a (Nat.max b r)
  refine ⟨k,?_⟩
  intro x hx n j
  have hx₁ := one_le_two.trans hx
  have A₀ : |A x| ≤ x^k := (ha x hx).trans (pow_le_pow_right₀ hx₁ (le_max_left _ _))
  have B₀ : |B x| ≤ x^k := (hb x hx).trans (pow_le_pow_right₀ hx₁ ((le_max_left b r).trans (le_max_right a _)))
  have R₀ : |R x| ≤ x^k := (hr x hx).trans (pow_le_pow_right₀ hx₁ ((le_max_right b r).trans (le_max_right a _)))
  have fac : (j.factorial:ℝ)^2*(n.factorial:ℝ)^2 ≤ ((n+j).factorial:ℝ)^2 := by
    rw [mul_comm,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n j)
  calc
    _ ≤ ((x^k)*(x^k)^j*(j.factorial:ℝ)^2)*(x^k)^n*(n.factorial:ℝ)^2 := by gcongr
    _ = x^(k*(n+j+1))*((j.factorial:ℝ)^2*(n.factorial:ℝ)^2) := by
      rw [pow_mul]; simp only [pow_add,pow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left fac (pow_nonneg (zero_le_one.trans hx₁) _)

end HasSeedScalePowerBound
end ChaplyginBlowup.Seed
