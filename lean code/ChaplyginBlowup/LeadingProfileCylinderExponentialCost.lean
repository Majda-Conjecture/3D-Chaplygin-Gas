import ChaplyginBlowup.LeadingProfileCylinderExponentCost
import ChaplyginBlowup.LeadingProfileFrameExponentialCost
import ChaplyginBlowup.LeadingProfileFrameGeometryCost
import ChaplyginBlowup.SoundProfileHomogeneousArrayEnvelope
import ChaplyginBlowup.SoundProfilePullbackExponentialCost

/-! Bound the initial cylinder prefactor and radius from the original
leading-wave estimates and both actual changes of variables. -/

noncomputable section

open Finset
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

set_option maxHeartbeats 18000000 in
theorem closedLeadingProfileCylinderWordCosts_le_exp {Cg Ct A r ρ H L frameNorm w R Dpos dY
    Δinv Jinv Δ Jdet H₂ H₀ U : ℝ} (N : ℕ) (hU : 1 ≤ U)
    (hCg : 0 ≤ Cg) (hCt : 0 ≤ Ct) (hA : 0 ≤ A) (hAU : A ≤ U)
    (hr : 1 ≤ r) (hrU : r ≤ Real.exp U) (hρ : 1 ≤ ρ) (hρU : ρ ≤ Real.exp U)
    (hH : 0 ≤ H) (hHU : H ≤ Real.exp U) (hL : 0 ≤ L) (hLU : L ≤ Real.exp U)
    (hFrame : 0 ≤ frameNorm) (hFrameU : frameNorm ≤ Real.exp U)
    (hw : 0 ≤ w) (hw' : w ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hDpos : 0 ≤ Dpos) (hDposU : Dpos ≤ Real.exp U) (hdY : 0 ≤ dY) (hdYU : dY ≤ Real.exp U)
    (hΔinv : 0 ≤ Δinv) (hΔinvU : Δinv ≤ Real.exp U) (hJinv : 0 ≤ Jinv) (hJinvU : Jinv ≤ Real.exp U)
    (hΔ : 0 ≤ Δ) (hΔU : Δ ≤ Real.exp U) (hJdet : 0 ≤ Jdet) (hJdetU : Jdet ≤ Real.exp U)
    (h₂ : 0 ≤ H₂) (h₂U : H₂ ≤ Real.exp U) (h₀ : 0 ≤ H₀) (h₀U : H₀ ≤ Real.exp U) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let V := (171+15*Cg*(2:ℝ)^32+2*Real.exp 1)*Q^31*U
    let cost := closedLeadingProfileCylinderWordCosts Cg Ct A r ρ H L θ frameNorm w R Dpos dY
      Δinv Jinv Δ Jdet H₂ H₀ N
    cost.1 ≤ Real.exp ((272+10*Ct*(2:ℝ)^31)*Q^18*V) ∧
      cost.2.2 ≤ Real.exp (24*Q*V) := by
  intro Q θ V cost
  let C := closedProfileFrameWordCosts Cg A r H L θ frameNorm N
  let B := (160+15*Cg*(2:ℝ)^32)*Q^31*U
  let rΓ := 2*max r (2*r*(1+3*(1+H)^2*(frameNorm*H)^2))
  let rₗ := 2*(ρ*((Dpos+1)*(4*r)+2)*Real.exp A)
  let s := max rₗ rΓ
  let DD := ((1+Δinv/R)^(2*w)*Jinv)^(1/(2:ℝ≥0∞)).toReal
  let D₂ := ((1+Δ/R)^(2*w)*Jdet)^(1/(2:ℝ≥0∞)).toReal
  let HB₂ := leadingProfileLabelWordCap C.projection Δinv Jinv w R 2 H₂
  let HB₀ := leadingProfileLabelWordCap C.projection Δinv Jinv 0 R ∞ H₀
  let HB := max HB₂ HB₀
  let AΓ := A+θ*(1+A)
  let AW : ℕ → ℝ := Nat.rec AΓ (fun _ b => b+θ*(1+b))
  have hU₀ := zero_le_one.trans hU
  have hr₀ := zero_le_one.trans hr
  have hR₀ := zero_le_one.trans hR
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hQ₀ := zero_le_one.trans hQ
  have hQ₃₁ : 1 ≤ Q^31 := one_le_pow₀ hQ
  have hQQ : Q ≤ Q^31 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ 31 by decide)
  have hUQ := le_mul_of_one_le_left hU₀ hQ₃₁
  have hBU : B+8*U ≤ V := by
    have hK : (8:ℝ) ≤ 11+2*Real.exp 1 := by linarith only [Real.exp_nonneg 1]
    have hPay := mul_le_mul hK hUQ hU₀ (by positivity : 0 ≤ 11+2*Real.exp 1)
    calc
      _ ≤ B+(11+2*Real.exp 1)*(Q^31*U) := add_le_add le_rfl hPay
      _ = V := by dsimp only [B,V]; ring
  have hBbase : 160*U ≤ B := by
    dsimp only [B]
    have hCost := mul_nonneg hCg (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^32) (by positivity : 0 ≤ Q^31*U))
    nlinarith only [hUQ,hCost]
  have h15U : 15*U ≤ V := by linarith only [hBU,hBbase,hU₀]
  have hUV : U ≤ V := by linarith only [h15U,hU₀]
  have hExp := Real.exp_le_exp.mpr hUV
  obtain ⟨hCQ,hCP,hCB,hCV⟩ := closedProfileFrameWordCosts_le_exp N hU hCg hAU hr₀ hrU hH hHU hL hLU hFrame hFrameU
  obtain ⟨hCQ₀,hCP₀,hCB₀,hCV₀⟩ := closedProfileFrameWordCosts_nonneg (Cs := Cg) (A := A) (θ := θ)
    N hr₀ hH hL hFrame
  have hFrameRadius := closedProfileFrameWordRadius_le_exp hU hr₀ hrU hH hHU hFrame hFrameU
  have hDD := profilePullbackWeightDistortion_le_exp hU hR hΔinv hΔinvU hJinv hJinvU hw hw'
  have hD₂ := profilePullbackWeightDistortion_le_exp hU hR hΔ hΔU hJdet hJdetU hw hw'
  have hMul {x y a b : ℝ} (hy : 0 ≤ y) (hx : x ≤ Real.exp a) (hy' : y ≤ Real.exp b) :
      x*y ≤ Real.exp (a+b) := by
    rw [Real.exp_add]
    exact mul_le_mul hx hy' hy (Real.exp_nonneg _)
  have hTwo : (2:ℝ) ≤ Real.exp U := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
  have hAdd {x y a : ℝ} (hx : x ≤ Real.exp a) (hy : y ≤ Real.exp a) : x+y ≤ Real.exp (a+U) := by
    calc
      _ ≤ Real.exp a+Real.exp a := add_le_add hx hy
      _ = Real.exp a*2 := by ring
      _ ≤ Real.exp a*Real.exp U := mul_le_mul_of_nonneg_left hTwo (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  have hConst (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.exp (x*U) :=
    (le_mul_of_one_le_right hx hU).trans (by linarith only [Real.add_one_le_exp (x*U)])
  have hDD₀ : 0 ≤ DD := by dsimp only [DD]; positivity
  have hHB₂ : HB₂ ≤ Real.exp (B+8*U) := by
    have h := hMul (mul_nonneg hDD₀ h₂) (hMul hCP₀ (hConst 3 (by norm_num)) hCP) (hMul h₂ hDD h₂U)
    exact h.trans_eq (congrArg Real.exp (by ring))
  have hHB₀eq : HB₀ = 3*C.projection*H₀ := by
    simp only [HB₀,leadingProfileLabelWordCap,ENNReal.toReal_div,ENNReal.toReal_top,div_zero,Real.rpow_zero,one_mul]
  have hHB₀ : HB₀ ≤ Real.exp (B+8*U) := by
    rw [hHB₀eq]
    exact (hMul h₀ (hMul hCP₀ (hConst 3 (by norm_num)) hCP) h₀U).trans
      (Real.exp_le_exp.mpr (by linarith only [hU₀]))
  have hHB : HB ≤ Real.exp V := (max_le hHB₂ hHB₀).trans (Real.exp_le_exp.mpr hBU)
  have hHBpos : 0 ≤ HB := by
    apply le_trans _ (le_max_left _ _)
    exact mul_nonneg (mul_nonneg (by norm_num) hCP₀) (mul_nonneg hDD₀ h₂)
  have hs : 0 < s := by
    have hRΓ : 0 < rΓ := mul_pos zero_lt_two (zero_lt_one.trans_le (hr.trans (le_max_left _ _)))
    exact hRΓ.trans_le (le_max_right _ _)
  have hrl : rₗ ≤ Real.exp (11*U) := by
    have hD := hAdd hDposU (Real.one_le_exp hU₀)
    have h4 := hMul hr₀ (hConst 4 (by norm_num)) hrU
    have hBoth := hMul (mul_nonneg (by norm_num : 0 ≤ (4:ℝ)) hr₀) hD h4
    have hPlus := hAdd hBoth (hTwo.trans (Real.exp_le_exp.mpr (by linarith only [hU₀])))
    have h := hMul (Real.exp_nonneg _) (hMul (by positivity) (hMul (zero_le_one.trans hρ) hTwo hρU) hPlus)
      (Real.exp_le_exp.mpr hAU)
    calc
      _ = (2*ρ*(((Dpos+1)*(4*r))+2))*Real.exp A := by dsimp only [rₗ]; ring
      _ ≤ _ := h.trans_eq (congrArg Real.exp (by ring))
  have hsU : s ≤ Real.exp V :=
    (max_le (hrl.trans (Real.exp_le_exp.mpr (by linarith only [hU₀]))) hFrameRadius).trans (Real.exp_le_exp.mpr h15U)
  have hθ : 0 ≤ θ := inv_nonneg.mpr (by positivity)
  have hθeq : 2*Q*θ ≤ 1 := (mul_inv_cancel₀ (by positivity : 2*Q ≠ 0)).le
  have hExpA := closedLeadingProfileCylinderWordCosts_exponent_le (Cg := Cg) (Ct := Ct) (r := r) (ρ := ρ)
    (H := H) (L := L) (frameNorm := frameNorm) (w := w) (R := R) (Dpos := Dpos) (dY := dY)
    (Δinv := Δinv) (Jinv := Jinv) (Δ := Δ) (Jdet := Jdet) (H₂ := H₂) (H₀ := H₀) (N := N) hA hθ hθeq
  have hAW₀ (j : ℕ) : 0 ≤ AW j := by
    induction j with
    | zero => change 0 ≤ A+θ*(1+A); positivity
    | succ j ih => change 0 ≤ AW j+θ*(1+AW j); positivity
  have hAW (j : ℕ) (hj : j ≤ N) : 1+AW j ≤ V := by
    have hsum : AW j ≤ ∑ k ∈ range (N+1), AW k := single_le_sum (fun k _ => hAW₀ k) (mem_range.mpr (by omega))
    change 1+max A (∑ k ∈ range (N+1), AW k) ≤ Q*((1+A)*Real.exp 1) at hExpA
    calc
      _ ≤ 1+max A (∑ k ∈ range (N+1), AW k) := add_le_add le_rfl (hsum.trans (le_max_right _ _))
      _ ≤ _ := hExpA
      _ ≤ Q*((2*U)*Real.exp 1) := by gcongr; linarith only [hU,hAU]
      _ ≤ V := by
        have h := mul_le_mul_of_nonneg_right hQQ (by positivity : 0 ≤ (2*U)*Real.exp 1)
        dsimp only [V]
        have hCost := mul_nonneg hCg (by positivity : 0 ≤ (2:ℝ)^32*Q^31*U)
        nlinarith only [h,hCost,mul_nonneg (pow_nonneg hQ₀ 31) hU₀]
  have hEV : Real.exp B ≤ Real.exp V := Real.exp_le_exp.mpr (by linarith only [hBU,hU₀])
  have h := leadingHomogeneousArrayCosts_le_exp (A := AW) (Ct := Ct) N (hU.trans hUV) hCt hs hsU
    hr₀ (hrU.trans hExp) hdY (hdYU.trans hExp) hHBpos hHB hCQ₀ (hCQ.trans hEV) hCB₀ (hCB.trans hEV)
    hCV₀ (hCV.trans hEV) (hD₂.trans (Real.exp_le_exp.mpr (by linarith only [h15U,hU₀]))) hAW
  refine ⟨?_,h.2⟩
  dsimp only [cost,closedLeadingProfileCylinderWordCosts]
  simp only [ENNReal.toReal_div,ENNReal.toReal_top,div_zero,Real.rpow_zero,one_mul]
  simpa only [D₂,ENNReal.toReal_div] using h.1

end ChaplyginBlowup.Acoustic
