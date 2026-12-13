import ChaplyginBlowup.DerivativeWeight
import Mathlib.Analysis.SpecificLimits.Basic

/-! The Gevrey derivative weights absorb the commutator by one radius
derivative. Fixed-order shifts of compact data still have a summable norm. -/

noncomputable section

namespace ChaplyginBlowup.Seed

private theorem choose_succ_product_ge {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    m-j+1 ≤ j^2*m.choose j := by
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  have hi : i ≤ m := by omega
  have hsub : m-(i+1)+1 = m-i := by omega
  rw [hsub]
  calc
    _ = 1*(m-i) := (one_mul _).symm
    _ ≤ m.choose i*(m-i) := Nat.mul_le_mul_right _ (Nat.choose_pos hi)
    _ = m.choose (i+1)*(i+1) := (Nat.choose_succ_right_eq m i).symm
    _ ≤ m.choose (i+1)*((i+1)^2) := by
      apply Nat.mul_le_mul_left
      exact le_self_pow₀ (by omega) (by norm_num)
    _ = _ := mul_comm ..

set_option maxHeartbeats 2600000 in
theorem gevrey_commutator_factor {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    let l := m-j+1
    (m.choose j:ℝ)*(((j-1).factorial:ℝ)^2*(l.factorial:ℝ)^2)/(m.factorial:ℝ)^2 ≤ (l:ℝ) := by
  intro l
  let c := (m.choose j:ℝ)
  have hc : 0 < c := by
    dsimp only [c]
    exact_mod_cast Nat.choose_pos hjm
  have hJ : 0 < (j:ℝ) := by exact_mod_cast hj
  have hL : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hmFac : 0 < (m.factorial:ℝ) := by positivity
  have hp : (m.factorial:ℝ) =
      c*((j:ℝ)*((j-1).factorial:ℝ))*((m-j).factorial:ℝ) := by
    have h : j = j-1+1 := by omega
    have hJfac : j.factorial = j*(j-1).factorial := by
      conv_lhs => rw [h]
      rw [Nat.factorial_succ]
      exact congrArg (fun k => k*(j-1).factorial) h.symm
    have hh := (Nat.choose_mul_factorial_mul_factorial hjm).symm
    rw [hJfac] at hh
    dsimp only [c]
    exact_mod_cast hh
  have hlFac : (l.factorial:ℝ) = (l:ℝ)*((m-j).factorial:ℝ) := by
    exact_mod_cast (Nat.factorial_succ (m-j))
  have hMain : (l:ℝ) ≤ (j:ℝ)^2*c := by
    dsimp only [l,c]
    exact_mod_cast choose_succ_product_ge hj hjm
  have hfactor :
      c*(((j-1).factorial:ℝ)^2*(l.factorial:ℝ)^2)/(m.factorial:ℝ)^2 =
        (l:ℝ)^2/((j:ℝ)^2*c) := by
    rw [hp,hlFac]
    have hjf : ((j-1).factorial:ℝ) ≠ 0 := by positivity
    have hmjf : ((m-j).factorial:ℝ) ≠ 0 := by positivity
    field_simp <;> ring
  change c*(((j-1).factorial:ℝ)^2*(l.factorial:ℝ)^2)/(m.factorial:ℝ)^2 ≤ (l:ℝ)
  rw [hfactor]
  exact (div_le_iff₀ (mul_pos (sq_pos_of_pos hJ) hc)).mpr
    (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hMain hL.le)

theorem gevrey_series_of_derivative_bound {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    {d : ℕ → ℝ} (hD : ∀ n, 0 ≤ d n)
    (h : ∀ n, d n ≤ A*R^n*(n.factorial:ℝ)^2) :
    let r := (2*R)⁻¹
    let a (n : ℕ) := r^n/(n.factorial:ℝ)^2*d n
    Summable a ∧ ∑' n, a n ≤ 2*A := by
  intro r a
  have hr : 0 < r := by positivity
  have hRr : r*R = 1/2 := by
    change (2*R)⁻¹*R = 1/2
    field_simp
  have hNon (n : ℕ) : 0 ≤ a n :=
    mul_nonneg (div_nonneg (pow_nonneg hr.le _) (sq_nonneg _)) (hD n)
  have hUpper (n : ℕ) : a n ≤ A*(1/2:ℝ)^n := calc
    _ ≤ r^n/(n.factorial:ℝ)^2*(A*R^n*(n.factorial:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (h n) (by positivity)
    _ = A*(r*R)^n := by
      rw [mul_pow]
      have hFac : (n.factorial:ℝ) ≠ 0 := by positivity
      field_simp
    _ = _ := by rw [hRr]
  have hGeom := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hG : Summable (fun n : ℕ => A*(1/2:ℝ)^n) := hGeom.mul_left A
  have ha := Summable.of_nonneg_of_le hNon hUpper hG
  refine ⟨ha,(ha.tsum_le_tsum hUpper hG).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)]
  ring

end ChaplyginBlowup.Seed
