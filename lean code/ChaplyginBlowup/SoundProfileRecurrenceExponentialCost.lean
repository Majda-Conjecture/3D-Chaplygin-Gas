import ChaplyginBlowup.SoundProfileTimeGradeBudget
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Exponential bounds for the two multiplicative recurrences in the
closed transverse estimate. The coefficients are paid for before choosing
the packet frequency. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open Finset

/-- A finite sum costs at most its number of terms times the common bound.
In exponential form the count enters additively. -/
theorem sum_range_le_exp_of_le_exp {a : ℕ → ℝ} {B : ℝ} (n : ℕ)
    (h : ∀ j < n, a j ≤ Real.exp B) :
    (∑ j ∈ range n, a j) ≤ Real.exp (B+(n:ℝ)) := by
  calc
    _ ≤ ∑ _j ∈ range n, Real.exp B := sum_le_sum fun j hj => h j (mem_range.mp hj)
    _ = (n:ℝ)*Real.exp B := by simp
    _ ≤ Real.exp (B+(n:ℝ)) := by
      rw [add_comm B,Real.exp_add]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp (n:ℝ))) (Real.exp_nonneg _)

/-- The multiplicative update used for both `HforceAt` and `HJ` adds one
copy of the logarithmic coefficient budget per recovered time derivative. -/
theorem profileMultiplicativeTimeRecurrence_le_exp
    {D : ℝ} {c : ℕ → ℝ} {A B : ℝ} (hD : D ≤ Real.exp A)
    (hB : 0 ≤ B) (N : ℕ) (hc : ∀ j < N, 0 ≤ c j ∧ c j ≤ Real.exp B) :
    ∀ j ≤ N, Nat.rec D (fun k h => h*(1+c k)) j ≤ Real.exp (A+(j:ℝ)*(1+B)) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using hD
  | succ k ih =>
    intro hk
    obtain ⟨hc₀,hck⟩ := hc k (Nat.lt_of_succ_le hk)
    have hCoef : 1+c k ≤ Real.exp (1+B) := by
      calc
        1+c k ≤ Real.exp B+Real.exp B := add_le_add (Real.one_le_exp hB) hck
        _ = 2*Real.exp B := by ring
        _ ≤ Real.exp (1+B) := by
          rw [Real.exp_add]
          exact mul_le_mul_of_nonneg_right (Real.exp_one_gt_two.le) (Real.exp_nonneg _)
    calc
      _ ≤ Real.exp (A+(k:ℝ)*(1+B))*Real.exp (1+B) :=
        mul_le_mul (ih ((Nat.le_succ k).trans hk)) hCoef
          (add_nonneg zero_le_one hc₀) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add,Nat.cast_succ]; congr 1; ring

set_option maxHeartbeats 4500000 in
/-- Pay the actual repeated time-word recovery, with the factor eight in
the radius and the sixteenth-order derivative weight. The initial
amplitude and transport prefactors are counted through `U`. -/
theorem profileShiftedTimeRecurrence_sum_le {A : ℕ → ℝ} {r U C H Cp : ℝ}
    (N p : ℕ) (hp : p ≤ N) (hU : 1 ≤ U) (hr : 0 < r) (hrU : r ≤ Real.exp U)
    (hC : 0 ≤ C) (hCU : C ≤ Real.exp U) (hH : H ≤ Real.exp U) (hCp : 0 ≤ Cp)
    (hA : ∀ j < p, 1+A j ≤ U) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let radius : ℕ → ℝ := Nat.rec r (fun _ s => 8*s)
    let cost (j : ℕ) := 4*radius j*Real.exp (Cp*(1+A j)*2^16*(θ⁻¹)^15)
    let cap : ℕ → ℝ := Nat.rec H (fun j s => s*(1+(2:ℝ)^p*(3*C*cost j)))
    (∑ j ∈ range (p+1), cap j) ≤ Real.exp ((27+Cp*(2:ℝ)^31)*Q^16*U) := by
  intro Q θ radius cost cap
  have hU₀ := zero_le_one.trans hU
  have hN₀ : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hQ : 1 ≤ Q := le_add_of_nonneg_left hN₀
  have hQ₀ := zero_le_one.trans hQ
  have hQ₁₅ : Q ≤ Q^15 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ 15 by decide)
  have hOne₁₅ : 1 ≤ Q^15 := hQ.trans hQ₁₅
  let D := Cp*(2:ℝ)^31
  let Y := (23+D)*Q^15*U
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hRadiusPos (j : ℕ) : 0 < radius j := by
    induction j with
    | zero => exact hr
    | succ j ih => exact mul_pos (by norm_num) ih
  have hRadius (j : ℕ) : radius j ≤ Real.exp (U+(j:ℝ)*8) := by
    rw [← Real.exp_log (hRadiusPos j)]
    apply Real.exp_le_exp.mpr
    rw [show Real.log (radius j) = Real.log r+(j:ℝ)*Real.log 8 from profileTimeRadius_log hr j]
    have hl := Real.log_le_log hr hrU
    rw [Real.log_exp] at hl
    have h8 : Real.log 8 ≤ 8 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
    exact add_le_add hl (mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg _))
  have hTwo : (2:ℝ)^p ≤ Real.exp (N:ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le N
    rw [← Real.exp_nat_mul, mul_one] at h
    exact (pow_le_pow_right₀ one_le_two hp).trans h
  have hCoefficient (j : ℕ) (hj : j < p) : 0 ≤ (2:ℝ)^p*(3*C*cost j) ∧
      (2:ℝ)^p*(3*C*cost j) ≤ Real.exp Y := by
    have hShift : Cp*(1+A j)*2^16*(θ⁻¹)^15 ≤ D*Q^15*U := by
      calc
        _ ≤ Cp*U*(2:ℝ)^16*(2*Q)^15 := by
          rw [show θ⁻¹ = 2*Q from inv_inv _]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA j hj) hCp) (by positivity)
        _ = _ := by dsimp only [D]; ring
    let E := Real.exp (Cp*(1+A j)*2^16*(θ⁻¹)^15)
    have hCost₀ : 0 ≤ cost j := by dsimp only [cost]; positivity [hRadiusPos j]
    refine ⟨mul_nonneg (by positivity) (mul_nonneg (by positivity) hCost₀),?_⟩
    have hCE : C*E ≤ Real.exp (U+D*Q^15*U) := by
      rw [Real.exp_add]
      exact mul_le_mul hCU (Real.exp_le_exp.mpr hShift) (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hPair : radius j*(C*E) ≤ Real.exp ((U+(j:ℝ)*8)+(U+D*Q^15*U)) := by
      rw [Real.exp_add]
      exact mul_le_mul (hRadius j) hCE (mul_nonneg hC (Real.exp_nonneg _)) (Real.exp_nonneg _)
    have h12 : (12:ℝ) ≤ Real.exp 12 := by linarith only [Real.add_one_le_exp (12:ℝ)]
    have hTwo12 : (2:ℝ)^p*12 ≤ Real.exp ((N:ℝ)+12) := by
      rw [Real.exp_add]
      exact mul_le_mul hTwo h12 (by norm_num) (Real.exp_nonneg _)
    have hRaw : (2:ℝ)^p*(3*C*cost j) ≤ Real.exp (((N:ℝ)+12)+((U+(j:ℝ)*8)+(U+D*Q^15*U))) := by
      rw [Real.exp_add]
      calc
        _ = ((2:ℝ)^p*12)*(radius j*(C*E)) := by dsimp only [cost,E]; ring
        _ ≤ _ := mul_le_mul hTwo12 hPair (by positivity [hRadiusPos j]) (Real.exp_nonneg _)
    apply hRaw.trans (Real.exp_le_exp.mpr ?_)
    have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj.le.trans hp
    have hNQ : (N:ℝ) ≤ Q^15 := (le_add_of_nonneg_right zero_le_one).trans hQ₁₅
    have hQU : Q^15 ≤ Q^15*U := le_mul_of_one_le_right (pow_nonneg hQ₀ _) hU
    have hUQ : U ≤ Q^15*U := le_mul_of_one_le_left hU₀ hOne₁₅
    dsimp only [Y]
    nlinarith only [hj',hNQ.trans hQU,hOne₁₅.trans hQU,hUQ]
  have hCap := profileMultiplicativeTimeRecurrence_le_exp hH hY p hCoefficient
  have hBound (j : ℕ) (hj : j < p+1) : cap j ≤ Real.exp (U+(N:ℝ)*(1+Y)) := by
    have hjp := Nat.le_of_lt_succ hj
    have hjN' : (j:ℝ) ≤ N := by exact_mod_cast hjp.trans hp
    exact (hCap j hjp).trans (Real.exp_le_exp.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hjN' (add_nonneg zero_le_one hY))))
  apply (sum_range_le_exp_of_le_exp (p+1) hBound).trans (Real.exp_le_exp.mpr ?_)
  have hQ₁₆ : 1 ≤ Q^16 := one_le_pow₀ hQ
  have hQU : Q^16 ≤ Q^16*U := le_mul_of_one_le_right (pow_nonneg hQ₀ _) hU
  have hUQ : U ≤ Q^16*U := le_mul_of_one_le_left hU₀ hQ₁₆
  have hQQ : Q ≤ Q^16 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ 16 by decide)
  have hNQ : (N:ℝ) ≤ Q := le_add_of_nonneg_right zero_le_one
  have hNY : (N:ℝ)*Y ≤ (23+D)*Q^16*U :=
    (mul_le_mul_of_nonneg_right hNQ hY).trans_eq (by dsimp only [Y]; ring)
  have hpQ : ((p+1:ℕ):ℝ) ≤ Q := by
    dsimp only [Q]
    exact_mod_cast Nat.add_le_add_right hp 1
  change _ ≤ (27+D)*Q^16*U
  nlinarith only [hNY,hUQ,hNQ.trans (hQQ.trans hQU),hpQ.trans (hQQ.trans hQU),pow_nonneg hQ₀ 16,hU₀]

end ChaplyginBlowup.Acoustic
