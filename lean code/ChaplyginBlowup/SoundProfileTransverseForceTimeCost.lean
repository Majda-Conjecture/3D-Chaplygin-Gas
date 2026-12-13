import ChaplyginBlowup.SoundProfileRecurrenceExponentialCost

/-! The exact force recurrence used before solving the transverse
equation. The power of the radius is the number of time recoveries. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

private theorem radiusRec_pos {r : ℝ} (hr : 0 < r) (j : ℕ) :
    (0:ℝ) < Nat.rec r (fun _ s => 8*s) j := by
  induction j with
  | zero => exact hr
  | succ j ih => exact mul_pos (by norm_num) ih

private theorem shiftedForceExponent_le {A θ : ℝ} {N j : ℕ} (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (hj : j ≤ N) (hθN : (2*((N:ℝ)+1))*θ ≤ 1) :
    1+Nat.rec (A+θ*(1+A)) (fun _ s => s+θ*(1+s)) j ≤ (1+A)*Real.exp 1 := by
  have heq (i : ℕ) :
      1+Nat.rec (A+θ*(1+A)) (fun _ s => s+θ*(1+s)) i = (1+A)*(1+θ)^(i+1) := by
    induction i with
    | zero => change 1+(A+θ*(1+A)) = (1+A)*(1+θ)^1; ring
    | succ i ih =>
      let a := Nat.rec (motive := fun _ => ℝ) (A+θ*(1+A)) (fun _ s => s+θ*(1+s)) i
      change 1+(a+θ*(1+a)) = (1+A)*(1+θ)^(i+1+1)
      calc
        _ = (1+a)*(1+θ) := by ring
        _ = _ := by rw [show 1+a = _ from ih,pow_succ (1+θ) (i+1),mul_assoc]
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hj' : (j:ℝ) ≤ (N:ℝ) := by exact_mod_cast hj
  have hN₀ : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  calc
    (1+θ)^(j+1) ≤ Real.exp θ^(j+1) := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using Real.add_one_le_exp θ) _
    _ = Real.exp (((j:ℝ)+1)*θ) := by rw [← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (by linarith only [hj',hN₀]) hθ).trans hθN)

set_option maxHeartbeats 10000000 in
theorem closedTransverseForceTimeCosts_le_exp {A r Cs V F ρ D U UA : ℝ}
    (N p : ℕ) (hp : p ≤ N) (hU : 1 ≤ U) (hA : 0 ≤ A)
    (hAU : (1+A)*Real.exp 1 ≤ UA) (hUA : UA ≤ U)
    (hr : 0 < r) (hrU : r ≤ Real.exp U) (hCs : 0 ≤ Cs)
    (hV : 0 ≤ V) (hVU : V ≤ Real.exp U) (hFU : F ≤ Real.exp U)
    (hρ : 0 ≤ ρ) (hρU : ρ ≤ Real.exp U) (hD : 0 ≤ D) (hDU : D ≤ Real.exp U) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let AforceAt : ℕ → ℝ := Nat.rec (A+θ*(1+A)) (fun _ s => s+θ*(1+s))
    let rForceAt : ℕ → ℝ := Nat.rec r (fun _ s => 8*s)
    let forceCost (j : ℕ) := 4*rForceAt j*Real.exp (Cs*(1+AforceAt j)*2^16*(θ⁻¹)^15)
    let HforceAt : ℕ → ℝ := Nat.rec F (fun j h => h*(1+(2:ℝ)^p*(3*V*forceCost j)))
    let rf := ∑ j ∈ range (p+1), 2*(ρ*((D+1)*(4*rForceAt j)+2)*Real.exp (AforceAt j))
    1+AforceAt p ≤ UA ∧ (∑ j ∈ range (p+1), HforceAt j) ≤
      Real.exp ((27+Cs*(2:ℝ)^31)*Q^16*U) ∧ rf ≤ Real.exp (24*Q*U) := by
  intro Q θ AforceAt rForceAt forceCost HforceAt rf
  have hU₀ := zero_le_one.trans hU
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hQp : (p:ℝ) ≤ Q := by
    have h : (p:ℝ) ≤ (N:ℝ) := by exact_mod_cast hp
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  have hθ : 0 ≤ θ := inv_nonneg.mpr (by positivity)
  have hθN : (2*((N:ℝ)+1))*θ ≤ 1 := (mul_inv_cancel₀ (by positivity : 2*Q ≠ 0)).le
  have hAt (j : ℕ) (hj : j ≤ p) : 1+AforceAt j ≤ UA :=
    (shiftedForceExponent_le hA hθ (hj.trans hp) hθN).trans hAU
  refine ⟨hAt p le_rfl,profileShiftedTimeRecurrence_sum_le N p hp hU hr hrU hV hVU hFU hCs
    (fun j hj => (hAt j hj.le).trans hUA),?_⟩
  have hconst (k : ℝ) (hk : 0 ≤ k) : k ≤ Real.exp (k*U) :=
    (le_mul_of_one_le_right hk hU).trans (by linarith only [Real.add_one_le_exp (k*U)])
  have hmul {x y a b : ℝ} (hy : 0 ≤ y) (hx : x ≤ Real.exp a) (hy' : y ≤ Real.exp b) :
      x*y ≤ Real.exp (a+b) := by
    rw [Real.exp_add]
    exact mul_le_mul hx hy' hy (Real.exp_nonneg _)
  have hadd {x y a : ℝ} (hx : x ≤ Real.exp a) (hy : y ≤ Real.exp a) : x+y ≤ Real.exp (a+U) := by
    calc
      _ ≤ Real.exp a+Real.exp a := add_le_add hx hy
      _ = Real.exp a*2 := by ring
      _ ≤ _ := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU))
          (Real.exp_nonneg _)
  have hD₁ : D+1 ≤ Real.exp (2*U) := by
    simpa only [two_mul] using hadd hDU (Real.one_le_exp hU₀)
  have hOne (j : ℕ) (hj : j < p+1) :
      2*(ρ*((D+1)*(4*rForceAt j)+2)*Real.exp (AforceAt j)) ≤ Real.exp (12*U+8*(p:ℝ)) := by
    have hPos : 0 < rForceAt j := radiusRec_pos hr j
    have hjp := Nat.le_of_lt_succ hj
    have hjr : (j:ℝ) ≤ p := by exact_mod_cast hjp
    have hrj : rForceAt j ≤ Real.exp (U+8*(p:ℝ)) := by
      rw [← Real.exp_log hPos]
      apply Real.exp_le_exp.mpr
      rw [show Real.log (rForceAt j) = Real.log r+(j:ℝ)*Real.log 8 from profileTimeRadius_log hr j]
      have hb := Real.log_le_log hr hrU
      rw [Real.log_exp] at hb
      have hEight : Real.log 8 ≤ 8 := by
        linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)]
      exact add_le_add hb ((mul_le_mul_of_nonneg_left hEight (Nat.cast_nonneg _)).trans
        (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hjr (show 0 ≤ (8:ℝ) by norm_num)))
    have hProd := hmul (by positivity [hPos] : 0 ≤ 4*rForceAt j) hD₁ (hmul hPos.le (hconst 4 (by norm_num)) hrj)
    have hProd' : (D+1)*(4*rForceAt j) ≤ Real.exp (7*U+8*(p:ℝ)) := hProd.trans_eq (congrArg Real.exp (by ring))
    have h₂ : (2:ℝ) ≤ Real.exp (7*U+8*(p:ℝ)) := (hconst 2 (by norm_num)).trans
      (Real.exp_le_exp.mpr (by linarith only [hU₀,Nat.cast_nonneg (α := ℝ) p]))
    have hSum := hadd hProd' h₂
    have hExp : Real.exp (AforceAt j) ≤ Real.exp U := Real.exp_le_exp.mpr
      (by linarith only [(hAt j hjp).trans hUA])
    have hFirst := hmul (by positivity [hPos] : 0 ≤ (D+1)*(4*rForceAt j)+2) hρU hSum
    have hSecond := hmul (Real.exp_nonneg _) hFirst hExp
    exact (hmul (by positivity [hPos]) (hconst 2 (by norm_num)) hSecond).trans_eq (congrArg Real.exp (by ring))
  apply (sum_range_le_exp_of_le_exp (p+1) hOne).trans
  apply Real.exp_le_exp.mpr
  have hpU := le_mul_of_one_le_right (zero_le_one.trans hQ) hU
  have hUQ := le_mul_of_one_le_left hU₀ hQ
  push_cast
  nlinarith only [hQ,hQp,hpU,hUQ]

end ChaplyginBlowup.Acoustic
