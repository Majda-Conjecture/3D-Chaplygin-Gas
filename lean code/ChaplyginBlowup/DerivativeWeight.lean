import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! A fixed shift in the order of the derivative weights gives a constant independent of the order, radius, and weight parameter. -/
noncomputable section
namespace ChaplyginBlowup.DerivativeWeight

def weight (m : ℕ) (A R : ℝ) : ℝ :=
  R^m * (m.factorial : ℝ)^2 * Real.exp (A*(m:ℝ)^16)

private def D : ℝ := 1048576

private theorem absorption {m L θ : ℝ} (hm : 0 ≤ m) (hL : 1 ≤ L) (ht : 0 < θ) (ht' : θ ≤ 1) :
    D * L * (max m L)^15 ≤ θ*m^16 + D^16 * L^16 * (θ⁻¹)^15 := by
  have hD : 1 ≤ D := by norm_num [D]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hDL : L ≤ D*L := le_mul_of_one_le_left hL₀ hD
  by_cases h : D*L ≤ θ*m
  · have hLm : L ≤ m := (hDL.trans h).trans (mul_le_of_le_one_left hm ht')
    rw [max_eq_left hLm]
    have h₁ := mul_le_mul_of_nonneg_right h (pow_nonneg hm 15)
    calc
      _ ≤ θ*m^16 := h₁.trans_eq (by ring)
      _ ≤ _ := le_add_of_nonneg_right (by positivity [hD])
  · have hb : max m L ≤ D*L/θ := by
      apply max_le
      · apply (le_div_iff₀ ht).mpr
        linarith only [lt_of_not_ge h]
      · exact (le_div_iff₀ ht).mpr ((mul_le_of_le_one_right hL₀ ht').trans hDL)
    have hM₀ : 0 ≤ max m L := hm.trans (le_max_left _ _)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM₀ hb 15) (mul_nonneg (by linarith) hL₀ : 0 ≤ D * L)
    calc
      _ ≤ D^16 * L^16 * (θ⁻¹)^15 := h₂.trans_eq (by rw [div_eq_mul_inv]; ring)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg ht.le (pow_nonneg hm _))

private theorem elementary_losses {m l : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) :
    let L := 1+l
    let M := max m L
    (m+l)^16-m^16 ≤ D*L*M^15 ∧ (m+1)^15 ≤ D*L*M^15 ∧ 2*l*(m+l) ≤ D*L*M^15 := by
  let L := 1+l
  let M := max m L
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL₀ := zero_le_one.trans hL
  have hLM : L ≤ M := le_max_right _ _
  have hmM : m ≤ M := le_max_left _ _
  have hlL : l ≤ L := by dsimp [L]; linarith
  have hM := hL.trans hLM
  have hM₀ := zero_le_one.trans hM
  have hab : m+l ≤ 2*M := by linarith only [hmM,hlL,hLM]
  have hm1 : m+1 ≤ 2*M := by linarith only [hmM,hM]
  have hD : (16:ℝ)*2^15 ≤ D := by norm_num [D]
  have hpow := abs_pow_sub_pow_le (m+l) m 16
  have hml : m ≤ m+l := le_add_of_nonneg_right hl
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, add_sub_cancel_left, abs_of_nonneg hl,
    abs_of_nonneg hm, abs_of_nonneg (add_nonneg hm hl), max_eq_left hml] at hpow
  have h₁ : (m+l)^16-m^16 ≤ D*L*M^15 := by
    calc
      _ ≤ l * 16 * (m+l)^15 := (le_abs_self _).trans hpow
      _ ≤ L * 16 * (2*M)^15 := by gcongr
      _ = ((16:ℝ)*2^15) * L * M^15 := by ring
      _ ≤ _ := by gcongr
  have h₂ : (m+1)^15 ≤ D*L*M^15 := by
    calc
      _ ≤ (2*M)^15 := pow_le_pow_left₀ (by positivity) hm1 15
      _ = (2:ℝ)^15 * M^15 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((show (2:ℝ)^15 ≤ D by norm_num [D]).trans (le_mul_of_one_le_right (by norm_num [D]) hL)) (by positivity)
  have hm15 : M ≤ M^15 := by simpa only [pow_one] using pow_le_pow_right₀ hM (show 1 ≤ 15 by norm_num)
  have h₃ : 2*l*(m+l) ≤ D*L*M^15 := by
    calc
      _ ≤ 2*L*(2*M) := by gcongr
      _ = 4*L*M := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num [D] : (4:ℝ) ≤ D) hL₀)
        hm15 hM₀ (by positivity [show 0 ≤ D by norm_num [D]])
  exact ⟨h₁,h₂,h₃⟩

private theorem factorial_shift (m l : ℕ) :
    ((m+l).factorial : ℝ)^2 ≤ (m.factorial:ℝ)^2 * Real.exp (2*(l:ℝ)*((m:ℝ)+l)) := by
  have hn : (m+l).factorial ≤ m.factorial * (m+l)^l := by
    rw [← Nat.factorial_mul_ascFactorial]
    exact Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)
  have hh : ((m+l).factorial : ℝ) ≤ (m.factorial:ℝ) * ((m:ℝ)+l)^l := by exact_mod_cast hn
  have he : ((m:ℝ)+l)^l ≤ Real.exp ((l:ℝ)*((m:ℝ)+l)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp ((m:ℝ)+l)]) _
  have ht := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (m+l).factorial)
    (hh.trans (mul_le_mul_of_nonneg_left he (by positivity))) 2
  have e : Real.exp (2*(l:ℝ)*((m:ℝ)+l)) = Real.exp ((l:ℝ)*((m:ℝ)+l))^2 := by
    rw [mul_assoc (2:ℝ) (l:ℝ) ((m:ℝ)+l)]
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul ((l:ℝ)*((m:ℝ)+l)) 2
  rw [e,← mul_pow]
  exact ht

/-- Fixed-radius estimate with a single absolute constant for every derivative order. -/
theorem shift_cost (m l : ℕ) {A B R θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hR : 1 ≤ R) (ht : 0 < θ) (ht' : θ ≤ 1) :
    Real.exp (B*((m:ℝ)+1)^15) * weight (m+l) A R ≤
      R^l * Real.exp (D^16 * (1+A+B) * (1+(l:ℝ))^16 * (θ⁻¹)^15) *
        weight m (A+θ*(1+A+B)) R := by
  have h0 : 0 ≤ (1+A+B) := by linarith
  let loss := D * (1+(l:ℝ)) * (max (m:ℝ) (1+(l:ℝ)))^15
  obtain ⟨ha,hb,hl⟩ := elementary_losses (m := (m:ℝ)) (l := (l:ℝ)) (by positivity) (by positivity)
  have hcost := absorption (m := (m:ℝ)) (L := 1+(l:ℝ)) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l]) ht ht'
  have hlog : B*((m:ℝ)+1)^15 + A*((m:ℝ)+l)^16 + 2*(l:ℝ)*((m:ℝ)+l) ≤
      D^16 * (1+A+B) * (1+(l:ℝ))^16 * (θ⁻¹)^15 + (A+θ*(1+A+B))*(m:ℝ)^16 := by
    change ((m:ℝ)+l)^16-(m:ℝ)^16 ≤ loss at ha
    change ((m:ℝ)+1)^15 ≤ loss at hb
    change 2*(l:ℝ)*((m:ℝ)+l) ≤ loss at hl
    change loss ≤ _ at hcost
    linarith only [mul_le_mul_of_nonneg_left ha hA,mul_le_mul_of_nonneg_left hb hB,hl,
      mul_le_mul_of_nonneg_left hcost h0]
  let P := R^(m+l) * (m.factorial:ℝ)^2
  have hP : 0 ≤ P := mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) (sq_nonneg _)
  calc
    _ ≤ Real.exp (B*((m:ℝ)+1)^15) *
        (R^(m+l) * ((m.factorial:ℝ)^2 * Real.exp (2*(l:ℝ)*((m:ℝ)+l))) * Real.exp (A*(((m:ℝ)+l)^16))) := by
          unfold weight
          rw [Nat.cast_add]
          gcongr
          exact factorial_shift m l
    _ = P * Real.exp (B*((m:ℝ)+1)^15 + A*((m:ℝ)+l)^16 + 2*(l:ℝ)*((m:ℝ)+l)) := by
      simp only [P,Real.exp_add]; ring
    _ ≤ P * Real.exp _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) hP
    _ = _ := by simp only [P,weight,pow_add,Real.exp_add]; ring

theorem gevrey_radius_shift (m l : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    weight (m+l) 0 R ≤ (4*R)^l * (l.factorial:ℝ)^2 * weight m 0 (4*R) := by
  have hnat : (m+l).factorial ≤ 2^(m+l)*m.factorial*l.factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  have hreal : ((m+l).factorial:ℝ) ≤ (2:ℝ)^(m+l)*m.factorial*l.factorial := by exact_mod_cast hnat
  have hs := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (m+l).factorial) hreal 2
  have hex (n:ℕ) : ((2:ℝ)^n)^2 = 4^n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  simp only [weight,zero_mul,Real.exp_zero,mul_one]
  calc
    _ ≤ R^(m+l)*(((2:ℝ)^(m+l)*m.factorial*l.factorial)^2) :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg (zero_le_one.trans hR) _)
    _ = _ := by simp only [mul_pow,hex,pow_add]; ring

theorem lemma_3_4 : ∃ C : ℝ, 0 < C ∧ ∀ (m l : ℕ) (A B R θ : ℝ),
    0 ≤ A → 0 ≤ B → 1 ≤ R → 0 < θ → θ ≤ 1 →
    Real.exp (B*((m:ℝ)+1)^15) * weight (m+l) A R ≤
      R^l * Real.exp (C*(1+A+B)*(1+(l:ℝ))^16*(θ⁻¹)^15) * weight m (A+θ*(1+A+B)) R ∧
    weight (m+l) 0 R ≤ (4*R)^l * (l.factorial:ℝ)^2 * weight m 0 (4*R) := by
  exact ⟨D^16, by norm_num [D], fun m l _ _ _ _ hA hB hR ht ht' =>
    ⟨shift_cost m l hA hB hR ht ht',gevrey_radius_shift m l hR⟩⟩

end ChaplyginBlowup.DerivativeWeight
