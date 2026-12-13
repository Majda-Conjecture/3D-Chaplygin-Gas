import ChaplyginBlowup.CompleteFlowOrderCost

/-! Compare the weighted radial factor in the actual two-time flow
estimate with the already counted unweighted partitions. The ratio of the
two radial factors contributes at most exp(r (r-1)^2). -/
noncomputable section
namespace ChaplyginBlowup.Seed
open Acoustic

theorem weighted_complete_flow_order_cost {T K L P d aw R : ℝ}
    (ht : 0 ≤ T) (hk : 1 ≤ K) (hl : 1 ≤ L) (hp : 2 ≤ P)
    (hd : 0 ≤ d) (hr : 1 ≤ R) (ha : |aw| ≤ 3/2) (e r : ℕ) (ord : 2 ≤ r)
    (pt : 1+T ≤ P^e) (pk : K ≤ P^e) (pl : L ≤ P^e) :
    let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let m := r-1
    let N := Fintype.card (Σ i : Fin r, {c : OrderedFinpartition (i.val+1) // 2 ≤ c.length})
    let E := (1+T)*L*(D*(3:ℝ)^m)^(r+1)*(2*(m:ℝ)+|aw|/R)^((m:ℝ)^2/2)
    let J := ((1+d)^(2*aw)*(6*K^6))^(1/2:ℝ)
    (2*((N:ℝ)+1)*E)^r*J*(1+K^2)^(2*r) ≤
      (1+d)^aw*P^((6*e+3)*(r+1))*Real.exp ((9+Real.log D)*((r:ℝ)+1)^4) := by
  intro D m N E J
  let y : ℝ := m
  let x := (r:ℝ)+1
  let γ := y^2/2
  let W := (1+T)*L*(D*(3:ℝ)^m)^(r+1)
  let E₀ := W*(2*y)^γ
  let b := 2*((N:ℝ)+1)
  let Q := (1+K^2)^(2*r)
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have ym : 1 ≤ y := by
    change (1 : ℝ) ≤ (m : ℝ)
    exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  have yn : 0 ≤ y := zero_le_one.trans ym
  have wr : 0 ≤ W := by
    have dp : 0 ≤ D := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
    have l₀ := zero_le_one.trans hl
    dsimp only [W]
    positivity
  have bn : 0 ≤ b := by dsimp only [b]; positivity
  have gn : 0 ≤ γ := by dsimp only [γ]; positivity
  have cn : 0 ≤ 2*y := by positivity
  have awr : |aw|/R ≤ 3/2 := (div_le_self (abs_nonneg aw) hr).trans ha
  have ew : E ≤ E₀*Real.exp (y^2) := by
    have double : 2*y+|aw|/R ≤ 2*y*2 := by linarith only [ym,awr]
    have hp₂ : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    have grow : (2:ℝ)^γ ≤ Real.exp (y^2) := calc
      _ ≤ (Real.exp 1)^γ := Real.rpow_le_rpow (by norm_num) hp₂ gn
      _ = Real.exp γ := by rw [← Real.exp_mul,one_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [γ]; nlinarith only [sq_nonneg y])
    have radial : (2*y+|aw|/R)^γ ≤ (2*y)^γ*Real.exp (y^2) := calc
      _ ≤ (2*y*2)^γ := Real.rpow_le_rpow (add_nonneg cn (div_nonneg (abs_nonneg aw) (zero_le_one.trans hr))) double gn
      _ ≤ _ := (Real.mul_rpow cn (by norm_num : (0:ℝ) ≤ 2)).le.trans
        (mul_le_mul_of_nonneg_left grow (Real.rpow_nonneg cn _))
    exact (mul_le_mul_of_nonneg_left radial wr).trans_eq (mul_assoc W _ _).symm
  have wz : 0 ≤ E := mul_nonneg wr (Real.rpow_nonneg (add_nonneg cn
    (div_nonneg (abs_nonneg aw) (zero_le_one.trans hr))) _)
  have powered : (b*E)^r ≤ (b*E₀)^r*Real.exp ((r:ℝ)*y^2) := by
    rw [Real.exp_nat_mul,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg bn wz)
      ((mul_le_mul_of_nonneg_left ew bn).trans_eq (mul_assoc b _ _).symm) r
  have dn : 0 ≤ 1+d := by linarith
  have jac : J = (1+d)^aw*Real.sqrt (6*K^6) := by
    dsimp only [J]
    rw [Real.mul_rpow (Real.rpow_nonneg dn _) (by positivity : 0 ≤ 6*K^6),← Real.rpow_mul dn,
      show (2*aw)*(1/2)=aw by ring,← Real.sqrt_eq_rpow]
  have part := completeFlow_unweighted_orderCost ht hk hl hp e r pt pk pl
  have unweighted : (b*E₀)^r*Real.sqrt (6*K^6)*Q ≤
      P^((6*e+3)*(r+1))*Real.exp ((8+Real.log D)*x^4) := part
  have yx : y ≤ x := (Nat.cast_le.mpr (Nat.sub_le r 1)).trans (le_add_of_nonneg_right zero_le_one)
  have rx : (r:ℝ) ≤ x := le_add_of_nonneg_right zero_le_one
  have degree : (r:ℝ)*y^2 ≤ x^4 := calc
    _ ≤ x*x^2 := mul_le_mul rx (pow_le_pow_left₀ yn yx 2) (sq_nonneg _) (zero_le_one.trans hx)
    _ = x^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx (by decide : 3 ≤ 4)
  have getexp : Real.exp ((8+Real.log D)*x^4)*Real.exp ((r:ℝ)*y^2) ≤ Real.exp ((9+Real.log D)*x^4) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [degree])
  have np : 0 ≤ P := zero_le_two.trans hp
  have nd := Real.rpow_nonneg dn aw
  rw [jac]
  calc
    _ ≤ ((b*E₀)^r*Real.exp ((r:ℝ)*y^2))*((1+d)^aw*Real.sqrt (6*K^6))*Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right powered (mul_nonneg nd (Real.sqrt_nonneg _)))
        (pow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _)
    _ = (1+d)^aw*((b*E₀)^r*Real.sqrt (6*K^6)*Q)*Real.exp ((r:ℝ)*y^2) := by ring
    _ ≤ (1+d)^aw*(P^((6*e+3)*(r+1))*Real.exp ((8+Real.log D)*x^4))*Real.exp ((r:ℝ)*y^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left unweighted nd) (Real.exp_pos _).le
    _ = ((1+d)^aw*P^((6*e+3)*(r+1)))*(Real.exp ((8+Real.log D)*x^4)*Real.exp ((r:ℝ)*y^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left getexp (mul_nonneg nd (pow_nonneg np _))

end ChaplyginBlowup.Seed
