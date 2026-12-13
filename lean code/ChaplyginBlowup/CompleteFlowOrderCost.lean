import ChaplyginBlowup.FlowVariationalPartition
import ChaplyginBlowup.SpatialOperatorEntries

/-! The factor in the complete-flow estimate on physical L² fits the
order dependence of the weighted right inverse. -/

noncomputable section

open Finset OrderedFinpartition

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 7500000 in
theorem completeFlow_partitionCount_upper (r : ℕ) :
    let N := Fintype.card (Σ j : Fin r, {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length})
    (N:ℝ)+1 ≤ Real.exp (5*((r:ℝ)+1)^2) := by
  intro N
  let x := (r:ℝ)+1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hCard (j : Fin r) :
      (Fintype.card {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length}:ℝ) ≤
        Real.exp (4*x^2) := by
    have h₀ : Fintype.card {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length} ≤
        Fintype.card (OrderedFinpartition (j.val+1)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hjx : ((j.val+1:ℕ):ℝ) ≤ x := by
      dsimp only [x]
      exact_mod_cast (Nat.succ_le_succ j.isLt.le)
    have hj₀ : 0 ≤ ((j.val+1:ℕ):ℝ) := Nat.cast_nonneg _
    have hSq := pow_le_pow_left₀ hj₀ hjx 2
    have hxx : x ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx₀]
    exact (by exact_mod_cast h₀ :
      (Fintype.card {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length}:ℝ) ≤
        (Fintype.card (OrderedFinpartition (j.val+1)):ℝ)).trans
      ((card_flowPartitions_le_exp (j.val+1)).trans (Real.exp_le_exp.mpr (by linarith)))
  have hN : (N:ℝ) ≤ (r:ℝ)*Real.exp (4*x^2) := by
    calc
      _ = ∑ j : Fin r, (Fintype.card {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length}:ℝ) :=
        by simp only [N,Fintype.card_sigma,Nat.cast_sum]
      _ ≤ ∑ _j : Fin r, Real.exp (4*x^2) := Finset.sum_le_sum (fun j _ => hCard j)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ (r:ℝ)*Real.exp (4*x^2)+Real.exp (4*x^2) :=
      add_le_add hN (Real.one_le_exp (by positivity))
    _ = x*Real.exp (4*x^2) := by dsimp only [x]; ring
    _ ≤ Real.exp x*Real.exp (4*x^2) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp x]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change x+4*x^2 ≤ 5*x^2
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx₀]

set_option maxHeartbeats 24000000 in
/-- The complete-flow factor has the same order growth for any
nonnegative radial coefficient bounded by the squared shifted order. -/
theorem completeFlow_orderCost_cubicLog_of_radial_le {T K L P C₁ : ℝ} (hT : 0 ≤ T)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 2 ≤ P) (a r : ℕ)
    (hTa : 1+T ≤ P^a) (hKa : K ≤ P^a) (hLa : L ≤ P^a)
    (hC₁ : 0 ≤ C₁) (hRadial : C₁ ≤ ((r:ℝ)+2)^2) :
    let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let m := r-1
    let N := Fintype.card (Σ j : Fin r, {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length})
    let E := (1+T)*L*(D*(3:ℝ)^m)^(r+1)*C₁^((m:ℝ)^2/2)
    (2*((N:ℝ)+1)*E)^r*Real.sqrt (6*K^6)*(1+K^2)^(2*r) ≤
      P^((6*a+3)*(r+1))*Real.exp ((8+Real.log D)*(((r:ℝ)+1)^3*max 1 (Real.log ((r:ℝ)+2)))) := by
  intro D m N E
  let x := (r:ℝ)+1
  let y : ℝ := m
  let h := max 1 (Real.log ((r:ℝ)+2))
  have hh : 1 ≤ h := le_max_left _ _
  have hh₀ := zero_le_one.trans hh
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx₀ := zero_le_one.trans hx
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hyx : y ≤ x := by
    dsimp only [x,y]
    exact (Nat.cast_le.mpr (Nat.sub_le r 1)).trans (le_add_of_nonneg_right zero_le_one)
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  have hK₀ := zero_le_one.trans hK
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hl : 0 ≤ Real.log D := Real.log_nonneg hD
  have hExp₃ : (3:ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp 2]
  have hThree : (3:ℝ)^m ≤ Real.exp (2*x) := calc
    _ ≤ (Real.exp 2)^m := pow_le_pow_left₀ (by norm_num) hExp₃ _
    _ = Real.exp (2*y) := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [y]; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hXsq : x^2 ≤ x^2*h := le_mul_of_one_le_right (sq_nonneg _) hh
  have hMatrix : (D*(3:ℝ)^m)^(r+1) ≤ Real.exp ((Real.log D+2)*x^2) := by
    have hW : D*(3:ℝ)^m ≤ Real.exp (Real.log D+2*x) := by
      rw [Real.exp_add,Real.exp_log hD₀]
      exact mul_le_mul_of_nonneg_left hThree hD₀.le
    calc
      _ ≤ (Real.exp (Real.log D+2*x))^(r+1) := pow_le_pow_left₀ (by positivity) hW _
      _ = Real.exp ((Real.log D+2*x)*x) := by
        rw [← Real.exp_nat_mul]
        congr 1
        simp [x,mul_comm]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hl (by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx₀] : 0 ≤ x^2-x)]
  have hRad : C₁^(y^2/2) ≤ Real.exp (x^2*h) := by
    have hh' : x+1 ≤ Real.exp h := calc
      _ = Real.exp (Real.log ((r:ℝ)+2)) := by rw [Real.exp_log (by positivity)]; dsimp only [x]; ring
      _ ≤ _ := Real.exp_le_exp.mpr (le_max_right _ _)
    have hXY : C₁ ≤ Real.exp (2*h) := calc
      _ ≤ (x+1)^2 := by simpa only [x,add_assoc,one_add_one_eq_two] using hRadial
      _ ≤ (Real.exp h)^2 := pow_le_pow_left₀ (by positivity) hh' 2
      _ = _ := by rw [pow_two,←Real.exp_add,two_mul]
    calc
      _ ≤ (Real.exp (2*h))^(y^2/2) := Real.rpow_le_rpow hC₁ hXY (by positivity)
      _ = Real.exp (y^2*h) := by rw [←Real.exp_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hyx 2) hh₀)
  have hE : E ≤ P^(2*a)*Real.exp ((Real.log D+3)*(x^2*h)) := by
    have hPoly : (1+T)*L ≤ P^(2*a) := by
      rw [Nat.mul_comm 2 a,pow_mul,pow_two]
      exact mul_le_mul hTa hLa (zero_le_one.trans hL) (by positivity)
    calc
      _ ≤ P^(2*a)*Real.exp ((Real.log D+2)*x^2)*Real.exp ((x^2*h)) := by
        exact mul_le_mul (mul_le_mul hPoly hMatrix (pow_nonneg (by positivity) _) (by positivity))
          hRad (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have h := mul_le_mul_of_nonneg_left hXsq (show 0 ≤ Real.log D+2 by positivity)
          nlinarith only [h])) (by positivity)
  have hN := completeFlow_partitionCount_upper r
  have hBase : 2*((N:ℝ)+1)*E ≤ P^(2*a+1)*Real.exp ((Real.log D+8)*(x^2*h)) := by
    calc
      _ ≤ P*Real.exp (5*x^2)*(P^(2*a)*Real.exp ((Real.log D+3)*(x^2*h))) := by
        exact mul_le_mul (mul_le_mul hP hN (by positivity) hP₀) hE (by
          dsimp only [E,y]
          positivity) (by positivity)
      _ = P^(2*a+1)*Real.exp (5*x^2+(Real.log D+3)*(x^2*h)) := by
        rw [pow_succ,Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hXsq])) (by positivity)
  have hPower : (2*((N:ℝ)+1)*E)^r ≤ P^((2*a+1)*r)*Real.exp ((Real.log D+8)*(x^3*h)) := by
    calc
      _ ≤ (P^(2*a+1)*Real.exp ((Real.log D+8)*(x^2*h)))^r :=
        pow_le_pow_left₀ (by dsimp only [E]; positivity) hBase _
      _ = P^((2*a+1)*r)*Real.exp (((Real.log D+8)*(x^2*h))*(r:ℝ)) := by
        rw [mul_pow,← pow_mul,← Real.exp_nat_mul,mul_comm (r:ℝ)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hrx : (r:ℝ) ≤ x := le_add_of_nonneg_right zero_le_one
        have h := mul_le_mul_of_nonneg_left hrx (show 0 ≤ (Real.log D+8)*(x^2*h) by positivity)
        nlinarith only [h])) (by positivity)
  have hSqrt : Real.sqrt (6*K^6) ≤ P^(3*a+2) := by
    have h : Real.sqrt (6*K^6) ≤ 3*K^3 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity)]
      nlinarith only [pow_nonneg hK₀ 6]
    have hP₂ : 3 ≤ P^2 := by
      nlinarith only [hP,mul_nonneg (sub_nonneg.mpr hP) hP₀]
    refine h.trans ?_
    rw [pow_add,show 3*a = a*3 by omega,pow_mul,mul_comm ((P^a)^3)]
    exact mul_le_mul hP₂ (pow_le_pow_left₀ hK₀ hKa _) (by positivity) (by positivity)
  have hSquare : 1+K^2 ≤ P^(2*a+1) := by
    have hA : 1 ≤ (P^a)^2 := one_le_pow₀ (one_le_pow₀ hP₁)
    calc
      _ ≤ (P^a)^2+(P^a)^2 := add_le_add hA (pow_le_pow_left₀ hK₀ hKa _)
      _ ≤ (P^a)^2*P := by rw [← two_mul,mul_comm 2]; exact mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := by rw [← pow_mul,Nat.mul_comm a 2,pow_succ]
  calc
    _ ≤ P^((2*a+1)*r)*Real.exp ((Real.log D+8)*(x^3*h))*P^(3*a+2)*(P^(2*a+1))^(2*r) :=
      mul_le_mul (mul_le_mul hPower hSqrt (Real.sqrt_nonneg _) (by positivity))
        (pow_le_pow_left₀ (by positivity) hSquare _) (by positivity) (by positivity)
    _ = P^((2*a+1)*r+(3*a+2)+(2*a+1)*(2*r))*Real.exp ((Real.log D+8)*(x^3*h)) := by
      simp only [pow_add,pow_mul]
      ring
    _ ≤ _ := by
      have hNat : (2*a+1)*r+(3*a+2)+(2*a+1)*(2*r) ≤ (6*a+3)*(r+1) := by
        rw [show (2*a+1)*r+(3*a+2)+(2*a+1)*(2*r) = (6*a+3)*r+(3*a+2) by ring, Nat.mul_add,Nat.mul_one]
        omega
      rw [show (8:ℝ)+Real.log D = Real.log D+8 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ hNat) (Real.exp_pos _).le

set_option maxHeartbeats 24000000 in
theorem completeFlow_unweighted_orderCost_cubicLog {T K L P : ℝ} (hT : 0 ≤ T)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 2 ≤ P) (a r : ℕ)
    (hTa : 1+T ≤ P^a) (hKa : K ≤ P^a) (hLa : L ≤ P^a) :
    let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let m := r-1
    let N := Fintype.card (Σ j : Fin r, {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length})
    let E := (1+T)*L*(D*(3:ℝ)^m)^(r+1)*(2*(m:ℝ))^((m:ℝ)^2/2)
    (2*((N:ℝ)+1)*E)^r*Real.sqrt (6*K^6)*(1+K^2)^(2*r) ≤
      P^((6*a+3)*(r+1))*Real.exp ((8+Real.log D)*(((r:ℝ)+1)^3*max 1 (Real.log ((r:ℝ)+2)))) := by
  have hr : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have hm : ((r-1:ℕ):ℝ) ≤ (r:ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
  exact completeFlow_orderCost_cubicLog_of_radial_le hT hK hL hP a r hTa hKa hLa
    (by positivity) (by nlinarith only [hm,hr,sq_nonneg (r:ℝ)])

/-- Changing the differentiated flow order from m to m+1 preserves the
cubic logarithmic growth in the background estimate. -/
theorem flowLogCubic_succ (m : ℕ) :
    ((m:ℝ)+2)^3*max 1 (Real.log ((m:ℝ)+3)) ≤
      16*(((m:ℝ)+1)^3*max 1 (Real.log ((m:ℝ)+2))) := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)+2)
    (show (m:ℝ)+2 ≤ 2*((m:ℝ)+1) by linarith only [hm]) 3
  have hs : (m:ℝ)+3 ≤ ((m:ℝ)+2)^2 := by nlinarith only [hm,sq_nonneg (m:ℝ)]
  have hlog : Real.log ((m:ℝ)+3) ≤ 2*Real.log ((m:ℝ)+2) := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) hs
  let H := max 1 (Real.log ((m:ℝ)+2))
  have hH : 1 ≤ H := le_max_left _ _
  have hlog2 : max 1 (Real.log ((m:ℝ)+3)) ≤ 2*H := max_le (by linarith only [hH])
    (hlog.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  exact (mul_le_mul hpow hlog2 (zero_le_one.trans (le_max_left _ _)) (by positivity)).trans_eq (by ring)

theorem flowLogCubic_le_fourth (n : ℕ) :
    ((n:ℝ)+1)^3*max 1 (Real.log ((n:ℝ)+2)) ≤ ((n:ℝ)+1)^4 := by
  have hlog : max 1 (Real.log ((n:ℝ)+2)) ≤ (n:ℝ)+1 := by
    apply max_le
    · exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    · have h := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+2 by positivity)
      linarith only [h]
  exact (mul_le_mul_of_nonneg_left hlog (show 0 ≤ ((n:ℝ)+1)^3 by positivity)).trans_eq
    (pow_succ _ 3).symm

set_option maxHeartbeats 24000000 in
theorem completeFlow_unweighted_orderCost {T K L P : ℝ} (hT : 0 ≤ T)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 2 ≤ P) (a r : ℕ)
    (hTa : 1+T ≤ P^a) (hKa : K ≤ P^a) (hLa : L ≤ P^a) :
    let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let m := r-1
    let N := Fintype.card (Σ j : Fin r, {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length})
    let E := (1+T)*L*(D*(3:ℝ)^m)^(r+1)*(2*(m:ℝ))^((m:ℝ)^2/2)
    (2*((N:ℝ)+1)*E)^r*Real.sqrt (6*K^6)*(1+K^2)^(2*r) ≤
      P^((6*a+3)*(r+1))*Real.exp ((8+Real.log D)*((r:ℝ)+1)^4) := by
  intro D m N E
  have h := completeFlow_unweighted_orderCost_cubicLog hT hK hL hP a r hTa hKa hLa
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_two.trans hP) _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (by norm_num) (Real.log_nonneg hD))
  exact flowLogCubic_le_fourth r

set_option maxHeartbeats 8200000 in
theorem completeFlow_composition_factor_cubicLog {P K J : ℝ} (hP : 2 ≤ P)
    (hK : 1 ≤ K) (hJ₀ : 0 ≤ J) (hJ : J ≤ 6*K^6) {a m : ℕ}
    (hm : 2 ≤ m) (hKa : K ≤ P^a) :
    let r := m-1
    let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let Z := (univ : Finset (OrderedFinpartition m)).filter (fun c => 2 ≤ c.length)
    (Z.card:ℝ)*(J^(1/2:ℝ)*(D*(3:ℝ)^r)^(m+1)*(2*(r:ℝ))^((r:ℝ)^2/2)*K^m) ≤
      P^((6*a+3)*(m+1))*Real.exp ((8+Real.log D)*(((m:ℝ)+1)^3*max 1 (Real.log ((m:ℝ)+2)))) := by
  intro r D Z
  let F (j : Fin m) := {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length}
  let N := Fintype.card (Sigma F)
  let E := (D*(3:ℝ)^r)^(m+1)*(2*(r:ℝ))^((r:ℝ)^2/2)
  let B := 2*((N:ℝ)+1)*E
  let j : Fin m := ⟨r,by dsimp only [r]; omega⟩
  have hZ : (Z.card:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (show Z.card ≤ N by
      calc
        _ = Fintype.card (F j) := by
          change Z.card = Fintype.card {c : OrderedFinpartition (r+1) // 2 ≤ c.length}
          rw [show r+1 = m by dsimp only [r]; omega]
          simp only [Z,Fintype.card_subtype]
        _ ≤ ∑ k : Fin m, Fintype.card (F k) :=
          single_le_sum (f := fun k : Fin m => Fintype.card (F k)) (fun _ _ => Nat.zero_le _) (mem_univ j)
        _ = N := Fintype.card_sigma.symm)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by dsimp only [r]; omega)
  have hE : 1 ≤ E := by
    dsimp only [E]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by norm_num))))
      (Real.one_le_rpow (by linarith) (by positivity))
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hN₁ : 1 ≤ 2*((N:ℝ)+1) := by linarith
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hN₁ hE
  have hZE : (Z.card:ℝ)*E ≤ B^m := by
    have h := mul_le_mul_of_nonneg_right (hZ.trans (show (N:ℝ) ≤ 2*((N:ℝ)+1) by linarith))
      (zero_le_one.trans hE)
    exact h.trans (by simpa only [pow_one] using pow_le_pow_right₀ hB (show 1 ≤ m by omega))
  have hJ' : J^(1/2:ℝ) ≤ Real.sqrt (6*K^6) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hJ
  have hKpow : K^m ≤ (1+K^2)^(2*m) := by
    have hK₂ : K ≤ 1+K^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (zero_le_one.trans hK)]
    exact (pow_le_pow_left₀ (zero_le_one.trans hK) hK₂ _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _)) (by omega))
  have hP₁ := one_le_two.trans hP
  have hCost := completeFlow_unweighted_orderCost_cubicLog (T := 0) (L := 1)
    le_rfl hK le_rfl hP a m (by rw [add_zero]; exact one_le_pow₀ hP₁)
      hKa (one_le_pow₀ hP₁)
  calc
    _ = ((Z.card:ℝ)*E)*J^(1/2:ℝ)*K^m := by dsimp only [E]; ring
    _ ≤ B^m*Real.sqrt (6*K^6)*(1+K^2)^(2*m) := by
      exact mul_le_mul (mul_le_mul hZE hJ' (Real.rpow_nonneg hJ₀ _) (by positivity))
        hKpow (by positivity) (by positivity)
    _ ≤ _ := by simpa only [B,E,N,F,D,r,add_zero,mul_one,one_mul] using hCost

set_option maxHeartbeats 8200000 in
theorem completeFlow_compositionTrace_factor_le {P K J : ℝ} (hP : 2 ≤ P)
    (hK : 1 ≤ K) (hJ₀ : 0 ≤ J) (hJ : J ≤ 6*K^6) {a m : ℕ}
    (hm : 2 ≤ m) (hKa : K ≤ P^a) :
    let r := m-1
    let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let Z := (univ : Finset (OrderedFinpartition m)).filter (fun c => 2 ≤ c.length)
    (Z.card:ℝ)*(J^(1/2:ℝ)*(D*(3:ℝ)^r)^(m+1)*(2*(r:ℝ))^((r:ℝ)^2/2)*K^m) ≤
      P^((6*a+3)*(m+1))*Real.exp ((8+Real.log D)*((m:ℝ)+1)^4) := by
  intro r D Z
  have h := completeFlow_composition_factor_cubicLog hP hK hJ₀ hJ hm hKa
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_two.trans hP) _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (flowLogCubic_le_fourth m)
    (add_nonneg (by norm_num) (Real.log_nonneg hD)))

end ChaplyginBlowup.Acoustic
