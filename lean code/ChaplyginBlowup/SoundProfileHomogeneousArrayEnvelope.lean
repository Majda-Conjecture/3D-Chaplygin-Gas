import ChaplyginBlowup.SoundProfileRecurrenceExponentialCost

/-! Pay the two exact recurrences and the pushforward readout of the
homogeneous leading-wave arrays. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open Finset

set_option maxHeartbeats 12000000 in
theorem leadingHomogeneousArrayCosts_le_exp {A : ℕ → ℝ} {Ct s r U HB CQ CB CV D₂ dY : ℝ}
    (N : ℕ) (hU : 1 ≤ U) (hCt : 0 ≤ Ct) (hs : 0 < s) (hsU : s ≤ Real.exp U)
    (hr : 0 ≤ r) (hrU : r ≤ Real.exp U) (hY : 0 ≤ dY) (hYU : dY ≤ Real.exp U)
    (hB₀ : 0 ≤ HB) (hB : HB ≤ Real.exp U) (hQ₀ : 0 ≤ CQ) (hQU : CQ ≤ Real.exp U)
    (hCB₀ : 0 ≤ CB) (hCBU : CB ≤ Real.exp U) (hCV₀ : 0 ≤ CV) (hCVU : CV ≤ Real.exp U)
    (hD₂U : D₂ ≤ Real.exp U) (hA : ∀ j ≤ N, 1+A j ≤ U) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let RW : ℕ → ℝ := Nat.rec s (fun _ r => 8*r)
    let HW := HB*(1+3*CB*(2:ℝ)^N)^N
    let loss (j : ℕ) := 4*RW j*Real.exp (Ct*(1+A j)*2^16*(θ⁻¹)^15)
    let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*CQ*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*CV*loss j)))
    let Rout (j : ℕ) := 2*(r*((dY+1)*(4*RW j)+2)*Real.exp (A j))
    let D := ∑ j ∈ range (N+1), (D₂*HJ j+HJ j)
    let rOut := max r (1+∑ j ∈ range (N+1), Rout j)
    D ≤ Real.exp ((272+10*Ct*(2:ℝ)^31)*Q^18*U) ∧ rOut ≤ Real.exp (24*Q*U) := by
  intro Q θ RW HW loss HJ Rout D rOut
  have hU₀ := zero_le_one.trans hU
  have hN₀ : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hQ : 1 ≤ Q := le_add_of_nonneg_left hN₀
  have hQpos := zero_le_one.trans hQ
  have hQ₂ : 1 ≤ Q^2 := one_le_pow₀ hQ
  have hNu : (N:ℝ) ≤ Q := le_add_of_nonneg_right zero_le_one
  have hQQ₂ : Q ≤ Q^2 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ 2 by decide)
  have hmul {x y a b : ℝ} (hy : 0 ≤ y) (hx : x ≤ Real.exp a) (hy' : y ≤ Real.exp b) :
      x*y ≤ Real.exp (a+b) := by
    rw [Real.exp_add]
    exact mul_le_mul hx hy' hy (Real.exp_nonneg _)
  have hpow {x a : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ Real.exp a) (m : ℕ) :
      x^m ≤ Real.exp ((m:ℝ)*a) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hx₀ hx _
  have hconst (a : ℝ) (ha : 0 ≤ a) : a ≤ Real.exp (a*U) :=
    (le_mul_of_one_le_right ha hU).trans (by linarith only [Real.add_one_le_exp (a*U)])
  have htwo : (2:ℝ) ≤ Real.exp U := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
  have hadd {x y a : ℝ} (hx : x ≤ Real.exp a) (hy : y ≤ Real.exp a) : x+y ≤ Real.exp (a+U) := by
    calc
      _ ≤ Real.exp a+Real.exp a := add_le_add hx hy
      _ = Real.exp a*2 := by ring
      _ ≤ Real.exp a*Real.exp U := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  have hTwoPow : (2:ℝ)^N ≤ Real.exp (N:ℝ) := by simpa only [mul_one] using hpow zero_le_two Real.exp_one_gt_two.le N
  have hBW : 1+3*CB*(2:ℝ)^N ≤ Real.exp (5*U+(N:ℝ)) := by
    have h := hmul (by positivity) (hmul hCB₀ (hconst 3 (by norm_num)) hCBU) hTwoPow
    have hs := hadd (Real.one_le_exp (by positivity : 0 ≤ (3*U+U)+(N:ℝ))) h
    exact hs.trans_eq (congrArg Real.exp (by ring))
  have hBW₀ : 0 ≤ 1+3*CB*(2:ℝ)^N := by positivity
  have hHW₀ : 0 ≤ HW := mul_nonneg hB₀ (pow_nonneg hBW₀ _)
  have hHW : HW ≤ Real.exp (U+(N:ℝ)*(5*U+(N:ℝ))) := by
    exact hmul (pow_nonneg hBW₀ _) hB (hpow hBW₀ hBW N)
  let U' := 10*Q^2*U
  have hU' : U ≤ U' := by
    have h := mul_le_mul_of_nonneg_right hQ₂ hU₀
    nlinarith only [h,hU₀]
  have hBase : (2:ℝ)^N*(3*CQ*HW) ≤ Real.exp U' := by
    have hFixed := hmul (mul_nonneg (by norm_num : 0 ≤ (3:ℝ)) hQ₀) hTwoPow
      (hmul hQ₀ (hconst 3 (by norm_num)) hQU)
    have h := mul_le_mul hFixed hHW hHW₀ (Real.exp_nonneg _)
    have hn := mul_le_mul_of_nonneg_right hNu hU₀
    have hq := mul_le_mul_of_nonneg_right hQQ₂ hU₀
    have hnn := pow_le_pow_left₀ hN₀ hNu 2
    have hpowU := le_mul_of_one_le_right (sq_nonneg Q) hU
    have huq := mul_le_mul_of_nonneg_right hQ₂ hU₀
    have hNq := hNu.trans (hQQ₂.trans hpowU)
    calc
      _ ≤ Real.exp ((N:ℝ)+(3*U+U))*Real.exp (U+(N:ℝ)*(5*U+(N:ℝ))) := by
        rw [show (2:ℝ)^N*(3*CQ*HW) = ((2:ℝ)^N*(3*CQ))*HW by ring]
        exact h
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [U']
        nlinarith only [hn,hq,hnn,hpowU,huq,hNq]
  have hLift := Real.exp_le_exp.mpr hU'
  have hJ := profileShiftedTimeRecurrence_sum_le N N le_rfl (hU.trans hU') hs (hsU.trans hLift)
    hCV₀ (hCVU.trans hLift) hBase hCt (fun j hj => (hA j hj.le).trans hU')
  have hD : D = (D₂+1)*(∑ j ∈ range (N+1), HJ j) := by
    dsimp only [D]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hRWPos (j : ℕ) : 0 < RW j := by
    induction j with
    | zero => exact hs
    | succ j ih => exact mul_pos (by norm_num) ih
  have hRW (j : ℕ) : RW j ≤ Real.exp (U+8*(j:ℝ)) := by
    rw [← Real.exp_log (hRWPos j)]
    apply Real.exp_le_exp.mpr
    rw [show Real.log (RW j) = Real.log s+(j:ℝ)*Real.log 8 from profileTimeRadius_log hs j]
    have hl := Real.log_le_log hs hsU
    rw [Real.log_exp] at hl
    have h8 : Real.log 8 ≤ 8 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
    simpa only [mul_comm 8 (j:ℝ)] using add_le_add hl (mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg j))
  have hY₁ : dY+1 ≤ Real.exp (2*U) := (hadd hYU (Real.one_le_exp hU₀)).trans_eq (congrArg Real.exp (by ring))
  have hOut (j : ℕ) (hj : j < N+1) : Rout j ≤ Real.exp (11*U+8*(N:ℝ)) := by
    have hW := hmul (hRWPos j).le (hconst 4 (by norm_num)) (hRW j)
    have hY₁W := hmul (by positivity [hRWPos j]) hY₁ hW
    have hY₁W' := hY₁W.trans (Real.exp_le_exp.mpr (show (2*U)+(4*U+(U+8*(j:ℝ))) ≤ 7*U+8*(N:ℝ) by
      have hj' : (j:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ hj
      linarith))
    have hY₁W₂ := hadd hY₁W' (htwo.trans (Real.exp_le_exp.mpr (by linarith only [hU₀,hN₀])))
    have hexp : Real.exp (A j) ≤ Real.exp U := Real.exp_le_exp.mpr (by linarith only [hA j (Nat.le_of_lt_succ hj)])
    have hR := hmul (Real.exp_nonneg _) (hmul (by positivity [hRWPos j]) hrU hY₁W₂) hexp
    exact (hmul (by positivity [hRWPos j]) htwo hR).trans_eq (congrArg Real.exp (by ring))
  constructor
  · have hEach (j : ℕ) : 0 ≤ HJ j := by
      induction j with
      | zero => change 0 ≤ (2:ℝ)^N*(3*CQ*HW); positivity
      | succ j ih =>
        change 0 ≤ HJ j*(1+(2:ℝ)^N*(3*CV*loss j))
        have hl : 0 ≤ loss j := by dsimp only [loss]; positivity [hRWPos j]
        exact mul_nonneg ih (by positivity)
    have hHJ₀ : 0 ≤ ∑ j ∈ range (N+1), HJ j := sum_nonneg fun j _ => hEach j
    rw [hD]
    have hD₂₁ : D₂+1 ≤ Real.exp (2*U) := (hadd hD₂U (Real.one_le_exp hU₀)).trans_eq (congrArg Real.exp (by ring))
    apply (hmul hHJ₀ hD₂₁ hJ).trans
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hQ : 1 ≤ Q^18) hU₀
    dsimp only [U']
    nlinarith only [h]
  · have hS := sum_range_le_exp_of_le_exp (N+1) hOut
    push_cast at hS
    change (∑ j ∈ range (N+1), Rout j) ≤ Real.exp (11*U+8*(N:ℝ)+Q) at hS
    have hS' := hadd (Real.one_le_exp (by positivity : 0 ≤ 11*U+8*(N:ℝ)+Q)) hS
    have hQU := le_mul_of_one_le_right hQpos hU
    have hUQ := le_mul_of_one_le_left hU₀ hQ
    exact max_le (hrU.trans (Real.exp_le_exp.mpr (by linarith only [hUQ,hU₀])))
      (hS'.trans (Real.exp_le_exp.mpr (by linarith only [hQU,hUQ,hNu])))

end ChaplyginBlowup.Acoustic
