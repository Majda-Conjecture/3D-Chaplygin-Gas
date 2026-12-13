import ChaplyginBlowup.SeedGevreyWordLimit
import ChaplyginBlowup.GevreyEnergyWeights
import Mathlib.Data.Nat.Choose.Bounds

/-! A fixed number of additional Sobolev derivatives changes the
Gevrey radius and the constant independently of the outer order. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

theorem factorial_add_sq_le (j n : ℕ) :
    ((j+n).factorial:ℝ)^2 ≤
      (4:ℝ)^j*(j.factorial:ℝ)^2*((4:ℝ)^n*(n.factorial:ℝ)^2) := by
  have hN : (j+n).factorial ≤ 2^(j+n)*j.factorial*n.factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial j n]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  have hR : ((j+n).factorial:ℝ) ≤ (2:ℝ)^(j+n)*(j.factorial:ℝ)*(n.factorial:ℝ) := by
    exact_mod_cast hN
  refine (pow_le_pow_left₀ (by positivity) hR 2).trans_eq ?_
  have hTwo (k : ℕ) : ((2:ℝ)^k)^2 = (4:ℝ)^k := by
    rw [← pow_mul,Nat.mul_comm k 2,pow_mul]
    norm_num
  rw [pow_add,mul_pow,mul_pow,mul_pow,hTwo,hTwo]
  ring

set_option maxHeartbeats 9200000 in
theorem gevreyCoordinateNorm_le_of_jet_growth {E : Type*} [NormedAddCommGroup E]
    (b n : ℕ) (Y : List (Fin 3) → E)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hY : ∀ l, ‖Y l‖ ≤ A*R^l.length*(l.length.factorial:ℝ)^2) :
    let J := ∑ j ∈ range (b+1), ∑ _ : Fin j → Fin 3, (1:ℝ)
    gevreyCoordinateNorm b n Y ≤
      (J*A*(4*R)^b*(b.factorial:ℝ)^2)*(12*R)^n*(n.factorial:ℝ)^2 := by
  intro J
  let P := A*(4*R)^b*(b.factorial:ℝ)^2*(4*R)^n*(n.factorial:ℝ)^2
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hP₁ (I : Fin n → Fin 3) (j : ℕ) (hj : j ∈ range (b+1)) (D : Fin j → Fin 3) :
      ‖Y (List.ofFn D++List.ofFn I)‖ ≤ P := by
    have hjb := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hF : (j.factorial:ℝ) ≤ (b.factorial:ℝ) := by exact_mod_cast Nat.factorial_le hjb
    have hPow : (4*R)^j ≤ (4*R)^b :=
      pow_le_pow_right₀ (by linarith only [hR] : (1:ℝ) ≤ 4*R) hjb
    calc
      _ ≤ A*R^(j+n)*((j+n).factorial:ℝ)^2 := by
        simpa only [List.length_append,List.length_ofFn] using hY (List.ofFn D++List.ofFn I)
      _ ≤ A*R^(j+n)*((4:ℝ)^j*(j.factorial:ℝ)^2*((4:ℝ)^n*(n.factorial:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (factorial_add_sq_le j n) (by positivity)
      _ = (A*(4*R)^j*(j.factorial:ℝ)^2)*(4*R)^n*(n.factorial:ℝ)^2 := by
        rw [pow_add,mul_pow,mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hPow hA) (pow_le_pow_left₀ (by positivity) hF 2)
          (sq_nonneg _) (by positivity)) (by positivity)) (sq_nonneg _)
  let S := (range (b+1)).sigma (fun j => (univ : Finset (Fin j → Fin 3)))
  have hBlock (I : Fin n → Fin 3) :
      Real.sqrt (∑ j ∈ range (b+1), ∑ D : Fin j → Fin 3, ‖Y (List.ofFn D++List.ofFn I)‖^2) ≤ J*P := by
    let Q (p : Σ j : ℕ, Fin j → Fin 3) := ‖Y (List.ofFn p.2++List.ofFn I)‖
    have hHex : (∑ j ∈ range (b+1), ∑ D : Fin j → Fin 3, ‖Y (List.ofFn D++List.ofFn I)‖^2) =
        ∑ p ∈ S, (Q p)^2 :=
      sum_sigma' (range (b+1)) (fun j => (univ : Finset (Fin j → Fin 3)))
        (fun _ D => ‖Y (List.ofFn D++List.ofFn I)‖^2)
    have hSum : (∑ p ∈ S, Q p) ≤ J*P := by
      calc
        _ ≤ ∑ _p ∈ S, P := sum_le_sum (fun p hp => hP₁ I p.1 (mem_sigma.mp hp).1 p.2)
        _ = ∑ j ∈ range (b+1), ∑ _D : Fin j → Fin 3, P :=
          (sum_sigma' (range (b+1)) (fun j => (univ : Finset (Fin j → Fin 3))) (fun _ _ => P)).symm
        _ = _ := by simp only [J,Finset.sum_mul,one_mul]
    have hSq := Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg (s := S) (f := Q)
      (fun p _ => norm_nonneg _))
    rw [Real.sqrt_sq (Finset.sum_nonneg fun p _ => norm_nonneg _)] at hSq
    rw [hHex]
    exact hSq.trans hSum
  unfold gevreyCoordinateNorm
  calc
    _ ≤ ∑ _I : Fin n → Fin 3, J*P := sum_le_sum (fun i _ => hBlock i)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat,P,show (12:ℝ)*R = 3*(4*R) by ring,mul_pow]
      ring

end ChaplyginBlowup.Seed
