import ChaplyginBlowup.DerivativeWeight

/-! Absorb the weighted flow prefactor and the integrated velocity
budget into the manuscript's order-sixteen class. The original factorial
is carried unchanged and no velocity or geometry factor is raised to it. -/
noncomputable section
namespace ChaplyginBlowup.Seed
open DerivativeWeight

theorem weighted_displacement_absorb_order {T radius dim H K A B : ℝ} {r : ℕ}
    (order : 1 ≤ r) (base : 1 ≤ B) (t₀ : 0 ≤ T) (radius₀ : 0 ≤ radius)
    (h₀ : 0 ≤ H) (k₀ : 0 ≤ K)
    (bt : T ≤ Real.exp B) (bd : radius ≤ Real.exp B) (bh : H ≤ Real.exp B)
    (bk : K ≤ Real.exp B) (ba : A ≤ B) (bC : dim ≤ B) :
    radius * (Real.exp B)^(9*(r+1)) * Real.exp (dim*((r:ℝ)+1)^4) *
      (T*((r:ℝ)*(H*weight r A K))) ≤ (r.factorial:ℝ)^2 * Real.exp (40*B*(r:ℝ)^16) := by
  let y : ℝ := r
  let z := B*y^16
  have hy : 1 ≤ y := by
    change (1 : ℝ) ≤ (r : ℝ)
    exact_mod_cast order
  have bn := zero_le_one.trans base
  have yn := zero_le_one.trans hy
  have pow16 : 1 ≤ y^16 := one_le_pow₀ hy
  have bz : B ≤ z := le_mul_of_one_le_right bn pow16
  have y16 : y ≤ y^16 := by simpa only [pow_one] using pow_le_pow_right₀ hy (by decide : 1 ≤ 16)
  have yz : y ≤ z := y16.trans (le_mul_of_one_le_left (pow_nonneg yn _) base)
  have eb := Real.exp_le_exp.mpr bz
  have costR : radius ≤ Real.exp z := bd.trans eb
  have costT : T ≤ Real.exp z := bt.trans eb
  have costH : H ≤ Real.exp z := bh.trans eb
  have count : y ≤ Real.exp z := yz.trans (by linarith only [Real.add_one_le_exp z])
  have grade : Real.exp (A*y^16) ≤ Real.exp z := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ba (pow_nonneg yn _))
  have power : K^r ≤ Real.exp z := calc
    _ ≤ (Real.exp B)^r := pow_le_pow_left₀ k₀ bk r
    _ = Real.exp (y*B) := (Real.exp_nat_mul B r).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by simpa only [z,mul_comm] using mul_le_mul_of_nonneg_left y16 bn)
  have coeff : (Real.exp B)^(9*(r+1)) ≤ Real.exp (18*z) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have born : 9*(y+1) ≤ 18*y^16 := by linarith only [hy,y16]
    have h := mul_le_mul_of_nonneg_right born bn
    push_cast
    dsimp only [y,z] at h ⊢
    linarith only [h]
  have fourth : (y+1)^4 ≤ 16*y^16 := calc
    _ ≤ (2*y)^4 := pow_le_pow_left₀ (by positivity) (by linarith only [hy]) 4
    _ = 16*y^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide : 4 ≤ 16)) (by norm_num)
  have partition : Real.exp (dim*(y+1)^4) ≤ Real.exp (16*z) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ B*(y+1)^4 := mul_le_mul_of_nonneg_right bC (by positivity)
      _ ≤ B*(16*y^16) := mul_le_mul_of_nonneg_left fourth bn
      _ = _ := by dsimp only [z]; ring
  calc
    _ = (r.factorial:ℝ)^2 * (radius * (Real.exp B)^(9*(r+1)) * Real.exp (dim*(y+1)^4) *
          T*y*H*K^r*Real.exp (A*y^16)) := by unfold weight; dsimp only [y]; ring
    _ ≤ (r.factorial:ℝ)^2 * (Real.exp z * Real.exp (18*z) * Real.exp (16*z) *
          Real.exp z * Real.exp z * Real.exp z * Real.exp z * Real.exp z) := by
      gcongr <;> first | assumption | positivity
    _ = _ := by
      simp only [← Real.exp_add]
      congr 2
      dsimp only [z,y]
      ring

end ChaplyginBlowup.Seed
