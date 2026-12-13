import ChaplyginBlowup.SeedAngularCutoff

/-! Construct the function η used to define the angular profile and prove Gevrey bounds for its derivatives of every order. -/
noncomputable section
open Set
open scoped ContDiff

namespace ChaplyginBlowup.GevreyCutoff

theorem rawBump_le_center (x : ℝ) : rawBump x ≤ rawBump 0 := by
  by_cases h₁ : x + 1 ≤ 0
  · have hz : rawBump x = 0 := by simp [rawBump, expNegInvGlue.zero_of_nonpos h₁]
    rw [hz]
    exact rawBump_nonneg 0
  by_cases h₂ : 1 - x ≤ 0
  · have hz : rawBump x = 0 := by simp [rawBump, expNegInvGlue.zero_of_nonpos h₂]
    rw [hz]
    exact rawBump_nonneg 0
  have ht : 0 < x + 1 := lt_of_not_ge h₁
  have hu : 0 < 1 - x := lt_of_not_ge h₂
  have hi : (2 : ℝ) ≤ (x+1)⁻¹ + (1-x)⁻¹ := by
    field_simp
    nlinarith [sq_nonneg x]
  calc
    rawBump x = Real.exp (-(x+1)⁻¹ + -(1-x)⁻¹) := by
      simp [rawBump, expNegInvGlue, h₁, h₂, Real.exp_add]
    _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    _ = rawBump 0 := by norm_num [rawBump, expNegInvGlue, ← Real.exp_add]

theorem rawBump_gevrey (n : ℕ) (x : ℝ) :
    |iteratedDeriv n rawBump x| ≤ 32^n * (n.factorial : ℝ)^2 := by
  let f := fun y : ℝ => expNegInvGlue (y + 1)
  let g := fun y : ℝ => expNegInvGlue (1 - y)
  have hf : ContDiff ℝ ∞ f := expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)
  have hg : ContDiff ℝ ∞ g := expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hb₁ (i : ℕ) : |iteratedDeriv i f x| ≤ 16^i * (i.factorial : ℝ)^2 := by
    simpa [f, iteratedDeriv_comp_add_const] using expNegInvGlue_gevrey_bound i (x + 1)
  have hb₂ (j : ℕ) : |iteratedDeriv j g x| ≤ 16^j * (j.factorial : ℝ)^2 := by
    simpa [g, iteratedDeriv_comp_const_sub, abs_mul, abs_pow] using expNegInvGlue_gevrey_bound j (1 - x)
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      |(n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n-i) g x| ≤
        n.choose i * ((16 : ℝ)^n * (n.factorial : ℝ)^2) := by
    have hn : i + (n-i) = n := by have := Finset.mem_range.mp hi; omega
    have hd := Nat.factorial_mul_factorial_dvd_factorial_add i (n-i)
    rw [hn] at hd
    have hfac : (i.factorial : ℝ) * ((n-i).factorial : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) hd
    simp only [abs_mul, Nat.abs_cast]
    calc
      _ ≤ (n.choose i : ℝ) * (16^i * (i.factorial : ℝ)^2) *
          (16^(n-i) * ((n-i).factorial : ℝ)^2) := by
        gcongr
        · exact hb₁ _
        · exact hb₂ _
      _ = (n.choose i : ℝ) * ((16^i * 16^(n-i)) * ((i.factorial : ℝ) * ((n-i).factorial : ℝ))^2) := by ring
      _ ≤ _ := by
        rw [← pow_add, hn]
        gcongr
  have hsum : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  have hf' : ContDiffAt ℝ n f x := hf.contDiffAt.of_le (mod_cast le_top)
  have hg' : ContDiffAt ℝ n g x := hg.contDiffAt.of_le (mod_cast le_top)
  rw [show rawBump = f * g from rfl, iteratedDeriv_mul hf' hg']
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum hterm
    _ = _ := by rw [← Finset.sum_mul, hsum, ← mul_assoc, ← mul_pow]; norm_num

/-- The angular cutoff `ϑ_ang` used to define the rescaled profiles. -/
def eta (x : ℝ) : ℝ := Seed.seedAngularBump x

theorem eta_smooth : ContDiff ℝ ∞ eta := Seed.seedAngularBump_contDiff

theorem eta_range (x : ℝ) : 0 ≤ eta x ∧ eta x ≤ 1 := Seed.seedAngularBump_range x

theorem eta_at_zero : eta 0 = 1 := Seed.seedAngularBump_zero

theorem eta_even (x : ℝ) : eta (-x) = eta x := Seed.seedAngularBump_even x

theorem eta_support : tsupport eta ⊆ Icc (-1/2 : ℝ) (1/2) := Seed.seedAngularBump_support

theorem eta_gevrey (n : ℕ) (x : ℝ) :
    |iteratedDeriv n eta x| ≤ Real.exp 1 * (130:ℝ)^n * (n.factorial : ℝ)^2 := by
  rw [← Real.norm_eq_abs,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact Seed.seedAngularBump_jet n x

end ChaplyginBlowup.GevreyCutoff
