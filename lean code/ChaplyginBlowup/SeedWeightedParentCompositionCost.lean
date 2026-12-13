import ChaplyginBlowup.SeedWeightedCompleteFlowOrderCost

/-! The tame composition in the physical flow class counts each partition
once. Bound that count with the same weighted factors as the full two-time
flow estimate, with the actual three-dimensional inverse Jacobian. -/

noncomputable section
open Finset
namespace ChaplyginBlowup.Seed
open Acoustic

theorem weighted_parent_composition_factor {d a R K P : ℝ} {r : ℕ}
    (hd : 0 ≤ d) (hR : 1 ≤ R) (ha : |a| ≤ 3/2) (hK : 1 ≤ K) (hP : 2 ≤ P)
    (cap : K ≤ P) (order : 2 ≤ r) :
    let m := r-1
    let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let parts := (univ : Finset (OrderedFinpartition r)).filter fun p => 2 ≤ p.length
    let J := (1+d)^(2*a)*(6*K^3)
    let E := (D*(3:ℝ)^m)^(r+1)*(2*(m:ℝ)+|a|/R)^((m:ℝ)^2/2)
    (parts.card:ℝ)*J^(1/2:ℝ)*E*(1+K)^r ≤
      (1+d)^a*P^(9*(r+1))*Real.exp ((9+Real.log D)*((r:ℝ)+1)^4) := by
  intro m D parts J E
  let F (j : Fin r) := {p : OrderedFinpartition (j.val+1) // 2 ≤ p.length}
  let N := Fintype.card (Sigma F)
  let B := 2*((N:ℝ)+1)*E
  have d₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by dsimp only [m]; omega)
  have hr : 0 ≤ R := zero_le_one.trans hR
  have base : 1 ≤ 2*(m:ℝ)+|a|/R := by linarith only [hm,div_nonneg (abs_nonneg a) hr]
  have e₁ : 1 ≤ E := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le d₁ (one_le_pow₀ (by norm_num))))
    (Real.one_le_rpow base (by positivity))
  have nonN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have bn : 1 ≤ 2*((N:ℝ)+1) := by linarith only [nonN]
  have b₁ : 1 ≤ B := one_le_mul_of_one_le_of_one_le bn e₁
  let j : Fin r := ⟨m,by dsimp only [m]; omega⟩
  have count : parts.card ≤ N := calc
    _ = Fintype.card (F j) := by
      change parts.card = Fintype.card {p : OrderedFinpartition (m+1) // 2 ≤ p.length}
      rw [show m+1=r by dsimp only [m]; omega]
      simp only [parts,Fintype.card_subtype]
    _ ≤ ∑ i : Fin r, Fintype.card (F i) :=
      single_le_sum (f := fun i : Fin r => Fintype.card (F i)) (fun _ _ => Nat.zero_le _) (mem_univ j)
    _ = N := Fintype.card_sigma.symm
  have nbound : (parts.card:ℝ) ≤ 2*((N:ℝ)+1) := by
    have smaller : (parts.card:ℝ) ≤ N := by exact_mod_cast count
    linarith only [smaller,nonN]
  have cost : (parts.card:ℝ)*E ≤ B^r :=
    (mul_le_mul_of_nonneg_right nbound (zero_le_one.trans e₁)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ b₁ (one_le_two.trans order))
  have k₀ := zero_le_one.trans hK
  have rad : 0 ≤ (1+d)^(2*a) := Real.rpow_nonneg (add_nonneg zero_le_one hd) _
  have jac : J^(1/2:ℝ) ≤ ((1+d)^(2*a)*(6*K^6))^(1/2:ℝ) := by
    apply Real.rpow_le_rpow (mul_nonneg rad (by positivity)) _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hK (by decide : 3 ≤ 6)) (by norm_num)) rad
  have ksq : K ≤ K^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ 2)
  have growth : (1+K)^r ≤ (1+K^2)^(2*r) :=
    (pow_le_pow_left₀ (add_nonneg zero_le_one k₀) (add_le_add le_rfl ksq) r).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg K)) (by omega))
  have orig := weighted_complete_flow_order_cost (T := 0) (L := 1) le_rfl hK le_rfl hP hd hR ha 1 r order
    (by simpa only [add_zero,pow_one] using one_le_two.trans hP)
    (by simpa only [pow_one] using cap) (by simpa only [pow_one] using one_le_two.trans hP)
  calc
    _ = ((parts.card:ℝ)*E)*J^(1/2:ℝ)*(1+K)^r := by ring
    _ ≤ B^r*((1+d)^(2*a)*(6*K^6))^(1/2:ℝ)*(1+K^2)^(2*r) :=
      mul_le_mul (mul_le_mul cost jac (Real.rpow_nonneg (mul_nonneg rad (by positivity)) _)
        (pow_nonneg (zero_le_one.trans b₁) _)) growth (pow_nonneg (add_nonneg zero_le_one k₀) _)
        (mul_nonneg (pow_nonneg (zero_le_one.trans b₁) _) (Real.rpow_nonneg (mul_nonneg rad (by positivity)) _))
    _ ≤ _ := by simpa only [B,E,N,F,D,m,add_zero,mul_one,one_mul] using orig

end ChaplyginBlowup.Seed
