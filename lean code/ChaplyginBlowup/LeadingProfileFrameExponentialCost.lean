import ChaplyginBlowup.LeadingProfileFrameWordCost
import ChaplyginBlowup.SoundProfileShiftSumExponentialCost

/-! Pay the measured Gram and transport arrays with the same finite
logarithmic budget as the original parent-flow data. -/

noncomputable section

namespace ChaplyginBlowup.Ray

open Acoustic Finset

set_option maxHeartbeats 12000000 in
theorem closedProfileFrameWordCosts_le_exp_at_time_grade {Cs A r H L frameNorm U : ℝ}
    (N p : ℕ) (hp : p ≤ N) (hU : 1 ≤ U) (hCs : 0 ≤ Cs) (hA : A ≤ U)
    (hr : 0 ≤ r) (hrU : r ≤ Real.exp U) (hH : 0 ≤ H) (hHU : H ≤ Real.exp U)
    (hL : 0 ≤ L) (hLU : L ≤ Real.exp U) (hFrame : 0 ≤ frameNorm) (hFrameU : frameNorm ≤ Real.exp U) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let C := closedProfileFrameWordCosts Cs A r H L θ frameNorm p
    let E := Real.exp ((160+15*Cs*(2:ℝ)^32)*Q^31*U)
    let Hq := frameNorm*H
    let ρ := 2*max r (2*r*(1+3*(1+H)^2*Hq^2))
    let shiftedFrame := ∑ j ∈ range (p+1), Hq*profileTimeFactor L j*ρ^(j+1)*
      Real.exp (Cs*(1+A)*(1+(↑(j+1:ℕ):ℝ))^16*(θ⁻¹)^15)
    C.frame ≤ E ∧ C.projection ≤ E ∧ C.generator ≤ E ∧ C.transport ≤ E ∧ shiftedFrame ≤ E := by
  intro Q θ C E Hq ρ shiftedFrame
  let Kf := 1+H
  let radius := 2*r*(1+3*Kf^2*Hq^2)
  let Ci := 2*Kf^2
  let Lp := max L (1+9*Ci*(6*Hq^2*((p:ℝ)+1)))
  let Qcap (k : ℕ) := Hq*profileTimeFactor Lp k
  let Icap (k : ℕ) := Ci*profileTimeFactor Lp k
  let Pcap (k : ℕ) := ∑ j ∈ range (k+1), 3*(Icap j*Qcap (k-j))
  let Bcap (k : ℕ) := 2*(∑ j ∈ range (k+1), 3*(Pcap j*Qcap (k-j)))
  let Acap (k : ℕ) := 3*H*H*((k:ℝ)+1)*profileTimeFactor L k
  have hU₀ := zero_le_one.trans hU
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hQ₀ := zero_le_one.trans hQ
  have hQ₂ : 1 ≤ Q^2 := one_le_pow₀ hQ
  have hQQ₂ : Q ≤ Q^2 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ 2 by decide)
  have hmul {x y a b : ℝ} (hy : 0 ≤ y) (hx : x ≤ Real.exp a) (hy' : y ≤ Real.exp b) :
      x*y ≤ Real.exp (a+b) := by
    rw [Real.exp_add]
    exact mul_le_mul hx hy' hy (Real.exp_nonneg _)
  have hplus {x a : ℝ} (ha : 0 ≤ a) (hx : x ≤ Real.exp a) : 1+x ≤ Real.exp (a+U) := by
    calc
      _ ≤ Real.exp a+Real.exp a := add_le_add (Real.one_le_exp ha) hx
      _ = Real.exp a*2 := by ring
      _ ≤ Real.exp a*Real.exp U := mul_le_mul_of_nonneg_left
        (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  have hconst (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.exp (x*U) :=
    (le_mul_of_one_le_right hx hU).trans (by linarith only [Real.add_one_le_exp (x*U)])
  have htwo : (2:ℝ) ≤ Real.exp U := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
  have hHq₀ : 0 ≤ Hq := mul_nonneg hFrame hH
  have hHq : Hq ≤ Real.exp (2*U) := (hmul hH hFrameU hHU).trans_eq (by rw [← two_mul])
  have hKf₀ : 0 ≤ Kf := add_nonneg zero_le_one hH
  have hKf : Kf ≤ Real.exp (2*U) := (hplus hU₀ hHU).trans_eq (by rw [← two_mul])
  have hKf₂ : Kf^2 ≤ Real.exp (4*U) := by
    rw [pow_two]
    exact (hmul hKf₀ hKf hKf).trans_eq (congrArg Real.exp (by ring))
  have hHq₂ : Hq^2 ≤ Real.exp (4*U) := by
    rw [pow_two]
    exact (hmul hHq₀ hHq hHq).trans_eq (congrArg Real.exp (by ring))
  have hCi₀ : 0 ≤ Ci := mul_nonneg zero_le_two (sq_nonneg _)
  have hCi : Ci ≤ Real.exp (5*U) := (hmul (sq_nonneg Kf) htwo hKf₂).trans_eq
    (congrArg Real.exp (by ring))
  have hRadius : radius ≤ Real.exp (14*U) := by
    have h := hmul (sq_nonneg Hq) (hmul (sq_nonneg Kf) (hconst 3 (by norm_num)) hKf₂) hHq₂
    have hb := hplus (by positivity : 0 ≤ 3*U+4*U+4*U) h
    exact (hmul (by positivity) (hmul hr htwo hrU) hb).trans_eq (congrArg Real.exp (by ring))
  have hρ₀ : 0 ≤ ρ := mul_nonneg zero_le_two (hr.trans (le_max_left _ _))
  have hρ : ρ ≤ Real.exp (15*U) :=
    (hmul (hr.trans (le_max_left _ _)) htwo (max_le
      (hrU.trans (Real.exp_le_exp.mpr (by linarith only [hU₀]))) hRadius)).trans_eq
      (congrArg Real.exp (by ring))
  have hLp₀ : 0 ≤ Lp := hL.trans (le_max_left _ _)
  have hPQ : (p:ℝ)+1 ≤ Q := by
    have h : (p:ℝ) ≤ N := by exact_mod_cast hp
    exact add_le_add h le_rfl
  have hLp : Lp ≤ Real.exp ((25+Q)*U) := by
    have hRight := hmul (by positivity : 0 ≤ (p:ℝ)+1) (hmul (sq_nonneg Hq) (hconst 6 (by norm_num)) hHq₂)
      ((hconst ((p:ℝ)+1) (by positivity)).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hPQ hU₀)))
    have hLeft := hmul hCi₀ (hconst 9 (by norm_num)) hCi
    have hBoth := hmul (by positivity : 0 ≤ 6*Hq^2*((p:ℝ)+1)) hLeft hRight
    have hLast := hplus (by positivity : 0 ≤ (9*U+5*U)+((6*U+4*U)+Q*U)) hBoth
    exact max_le (hLU.trans (Real.exp_le_exp.mpr (by nlinarith only [hU₀,mul_nonneg hQ₀ hU₀])))
      (hLast.trans_eq (congrArg Real.exp (by ring)))
  have hGrade {k : ℕ} (hk : k ≤ p) : (k:ℝ) ≤ Q :=
    (show (k:ℝ) ≤ (N:ℝ) by exact_mod_cast hk.trans hp).trans (le_add_of_nonneg_right zero_le_one)
  have hTime {k : ℕ} (hk : k ≤ p) : profileTimeFactor Lp k ≤ Real.exp (28*Q^2*U) := by
    apply (profileTimeFactor_le_exp_of_le_exp hLp₀ (by positivity) hLp k).trans
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right (hGrade hk) (by positivity : 0 ≤ (25+Q)*U)
    have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg k) (hGrade hk) 2
    have h₃ := mul_le_mul_of_nonneg_right hQQ₂ hU₀
    have h₄ := le_mul_of_one_le_right (sq_nonneg Q) hU
    nlinarith only [h₁,h₂,h₃,h₄]
  have hQcap {k : ℕ} (hk : k ≤ p) : Qcap k ≤ Real.exp (30*Q^2*U) := by
    apply (hmul (profileTimeFactor_nonneg hLp₀ k) hHq (hTime hk)).trans
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hQ₂ hU₀])
  have hIcap {k : ℕ} (hk : k ≤ p) : Icap k ≤ Real.exp (33*Q^2*U) := by
    apply (hmul (profileTimeFactor_nonneg hLp₀ k) hCi (hTime hk)).trans
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hQ₂ hU₀])
  have hPcap₀ (k : ℕ) : 0 ≤ Pcap k := sum_nonneg (fun j _ => by
    dsimp only [Icap,Qcap]
    positivity [profileTimeFactor_nonneg hLp₀ j,profileTimeFactor_nonneg hLp₀ (k-j)])
  have hPcap {k : ℕ} (hk : k ≤ p) : Pcap k ≤ Real.exp (67*Q^2*U) := by
    have hterms (j : ℕ) (hj : j < k+1) : 3*(Icap j*Qcap (k-j)) ≤ Real.exp (3*U+63*Q^2*U) := by
      have h := hmul (mul_nonneg hHq₀ (profileTimeFactor_nonneg hLp₀ (k-j)))
        (hIcap ((Nat.le_of_lt_succ hj).trans hk)) (hQcap ((Nat.sub_le ..).trans hk))
      have h' := hmul (mul_nonneg (mul_nonneg hCi₀ (profileTimeFactor_nonneg hLp₀ j))
        (mul_nonneg hHq₀ (profileTimeFactor_nonneg hLp₀ (k-j)))) (hconst 3 (by norm_num)) h
      exact h'.trans_eq (congrArg Real.exp (by ring))
    apply (sum_range_le_exp_of_le_exp (k+1) hterms).trans
    apply Real.exp_le_exp.mpr
    have h₁ : ((k+1:ℕ):ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast Nat.add_le_add_right (hk.trans hp) 1
    have h₂ := le_mul_of_one_le_right (sq_nonneg Q) hU
    nlinarith only [mul_le_mul_of_nonneg_right hQ₂ hU₀,h₁,hQQ₂,h₂]
  have hBcap {k : ℕ} (hk : k ≤ p) : Bcap k ≤ Real.exp (103*Q^2*U) := by
    have hterms (j : ℕ) (hj : j < k+1) : 3*(Pcap j*Qcap (k-j)) ≤ Real.exp (3*U+97*Q^2*U) := by
      have hQ₀' : 0 ≤ Qcap (k-j) := mul_nonneg hHq₀ (profileTimeFactor_nonneg hLp₀ (k-j))
      have h := hmul hQ₀' (hPcap ((Nat.le_of_lt_succ hj).trans hk)) (hQcap ((Nat.sub_le ..).trans hk))
      exact (hmul (mul_nonneg (hPcap₀ j) hQ₀') (hconst 3 (by norm_num)) h).trans_eq (congrArg Real.exp (by ring))
    have hS := sum_range_le_exp_of_le_exp (k+1) hterms
    have hS₀ : 0 ≤ ∑ j ∈ range (k+1), 3*(Pcap j*Qcap (k-j)) :=
      sum_nonneg fun j _ => mul_nonneg (by norm_num) (mul_nonneg (hPcap₀ j)
        (mul_nonneg hHq₀ (profileTimeFactor_nonneg hLp₀ (k-j))))
    apply (hmul hS₀ htwo hS).trans
    apply Real.exp_le_exp.mpr
    have h₁ : ((k+1:ℕ):ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast Nat.add_le_add_right (hk.trans hp) 1
    have h₂ := le_mul_of_one_le_right (sq_nonneg Q) hU
    nlinarith only [mul_le_mul_of_nonneg_right hQ₂ hU₀,h₁,hQQ₂,h₂]
  have hAcap {k : ℕ} (hk : k ≤ p) : Acap k ≤ Real.exp (10*Q^2*U) := by
    have h₁ : (k:ℝ)+1 ≤ Q := by dsimp only [Q]; exact_mod_cast Nat.add_le_add_right (hk.trans hp) 1
    have hK₀ : 0 ≤ (k:ℝ)+1 := by positivity
    have hK := (hconst ((k:ℝ)+1) hK₀).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₁ hU₀))
    have h := hmul (profileTimeFactor_nonneg hL k)
      (hmul hK₀ (hmul hH (hmul hH (hconst 3 (by norm_num)) hHU) hHU) hK)
      (profileTimeFactor_le_exp_of_le_exp hL hU₀ hLU k)
    apply h.trans
    apply Real.exp_le_exp.mpr
    have h₂ := mul_le_mul_of_nonneg_right hQQ₂ hU₀
    have h₃ := pow_le_pow_left₀ (Nat.cast_nonneg k) (hGrade hk) 2
    have h₄ := le_mul_of_one_le_right (sq_nonneg Q) hU
    have h₅ := mul_le_mul_of_nonneg_right (hGrade hk) hU₀
    nlinarith only [mul_le_mul_of_nonneg_right hQ₂ hU₀,h₂,h₃,h₄,h₅]
  let cost (F : ℕ → ℝ) (o : ℕ) := ∑ j ∈ range (p+1),
    F j*ρ^(j+o)*Real.exp (Cs*(1+A)*(1+(↑(j+o):ℝ))^16*(θ⁻¹)^15)
  have hCost (F : ℕ → ℝ) (o : ℕ) (ho : o ≤ 1) (hF : ∀ k ≤ p, F k ≤ Real.exp (103*Q^2*U)) :
      cost F o ≤ Real.exp ((160+15*Cs*(2:ℝ)^32)*Q^31*U) := by
    have hU' : 1 ≤ 15*U := by linarith only [hU]
    have h := profileDerivativeShiftSum_le_exp N p o hp ho hU' hCs
      (hA.trans (by linarith only [hU₀] : U ≤ 15*U)) hρ₀ hρ hF
    apply h.trans
    apply Real.exp_le_exp.mpr
    have hQ₃₁ : Q^2 ≤ Q^31 := pow_le_pow_right₀ hQ (by decide)
    have h₂ := mul_le_mul_of_nonneg_right hQ₃₁ hU₀
    have h₃ := mul_le_mul_of_nonneg_right (hQQ₂.trans hQ₃₁) hU₀
    have h₄ := le_mul_of_one_le_right (pow_nonneg hQ₀ 31) hU
    push_cast
    change _ ≤ (160+15*Cs*(2:ℝ)^32)*Q^31*U
    have hCount := hPQ.trans ((hQQ₂.trans hQ₃₁).trans h₄)
    nlinarith only [h₂,h₃,hCount]
  have hFrameCap {k : ℕ} (hk : k ≤ p) : Hq*profileTimeFactor L k ≤ Real.exp (103*Q^2*U) := by
    have h := hmul (profileTimeFactor_nonneg hL k) hHq (profileTimeFactor_le_exp_of_le_exp hL hU₀ hLU k)
    apply h.trans
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right hQ₂ hU₀
    have h₂ := mul_le_mul_of_nonneg_right ((hGrade hk).trans hQQ₂) hU₀
    have h₃ := pow_le_pow_left₀ (Nat.cast_nonneg k) (hGrade hk) 2
    have h₄ := le_mul_of_one_le_right (sq_nonneg Q) hU
    nlinarith only [h₁,h₂,h₃,h₄]
  have hAcap' {k : ℕ} (hk : k ≤ p) : Acap k ≤ Real.exp (103*Q^2*U) :=
    (hAcap hk).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg Q)) hU₀))
  exact ⟨hCost _ 0 (by decide) (fun _ hk => hFrameCap hk),hCost _ 0 (by decide) (fun _ hk =>
    (hPcap hk).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg Q)) hU₀))),
    hCost _ 1 le_rfl (fun _ hk => hBcap hk),hCost _ 0 (by decide) (fun _ hk => hAcap' hk),hCost _ 1 le_rfl (fun _ hk => hFrameCap hk)⟩


theorem closedProfileFrameWordCosts_le_exp {Cs A r H L frameNorm U : ℝ}
    (N : ℕ) (hU : 1 ≤ U) (hCs : 0 ≤ Cs) (hA : A ≤ U)
    (hr : 0 ≤ r) (hrU : r ≤ Real.exp U) (hH : 0 ≤ H) (hHU : H ≤ Real.exp U)
    (hL : 0 ≤ L) (hLU : L ≤ Real.exp U) (hFrame : 0 ≤ frameNorm) (hFrameU : frameNorm ≤ Real.exp U) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let C := closedProfileFrameWordCosts Cs A r H L θ frameNorm N
    let E := Real.exp ((160+15*Cs*(2:ℝ)^32)*Q^31*U)
    C.frame ≤ E ∧ C.projection ≤ E ∧ C.generator ≤ E ∧ C.transport ≤ E := by
  intro Q θ C E
  obtain ⟨hF,hP,hB,hV,_⟩ := closedProfileFrameWordCosts_le_exp_at_time_grade N N le_rfl
    hU hCs hA hr hrU hH hHU hL hLU hFrame hFrameU
  exact ⟨hF,hP,hB,hV⟩

end ChaplyginBlowup.Ray
