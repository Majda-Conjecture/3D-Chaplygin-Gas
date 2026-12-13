import ChaplyginBlowup.SoundProfileTransversePropagationCost

/-! The actual transverse label estimate has both a projected forcing
term and a history propagator term. Retain both in its radius and cap. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 14000000 in
theorem transverseLabelArrayCosts_le_exp {At : ℕ → ℝ}
    {Cm rUse rf Kf K₀ CP Cq Cq₁ Cp Cb Cv H₂ H₀ pullback dY U : ℝ}
    (N p : ℕ) (hp : p ≤ N) (hU : 1 ≤ U) (hCm : 0 ≤ Cm)
    (hr : 0 < rUse) (hrU : rUse ≤ Real.exp U) (hrf : 0 ≤ rf) (hrfU : rf ≤ Real.exp U)
    (hK : 0 ≤ Kf) (hKU : Kf ≤ Real.exp U) (hK₀ : 0 ≤ K₀) (hK₀U : K₀ ≤ Real.exp U)
    (hCP : 0 ≤ CP) (hCPU : CP ≤ Real.exp U) (hq : 0 ≤ Cq) (hqU : Cq ≤ Real.exp U)
    (hq₁ : 0 ≤ Cq₁) (hq₁U : Cq₁ ≤ Real.exp U) (hp₁ : 0 ≤ Cp) (hpU : Cp ≤ Real.exp U)
    (hb : 0 ≤ Cb) (hbU : Cb ≤ Real.exp U) (hv : 0 ≤ Cv) (hvU : Cv ≤ Real.exp U)
    (h₂ : 0 ≤ H₂) (h₂U : H₂ ≤ Real.exp U) (h₀ : 0 ≤ H₀) (h₀U : H₀ ≤ Real.exp U)
    (hPull : pullback ≤ Real.exp U) (hdY : 0 ≤ dY) (hdYU : dY ≤ Real.exp U)
    (hA : ∀ j ≤ p, 1+At j ≤ U) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let radius := 2*max (max (16*rUse*(1+3*Kf^2*Cq^2)) rf) 0*(1+K₀*(6*CP*Cq₁))
    let Hhom := 2*K₀*(6*CP*(H₂+H₀))
    let sMix := max rUse (max rf radius)
    let Fb := (2:ℝ)^p*(3*Cp*(H₂+H₀))
    let HW := (Fb+Hhom)*(1+3*Cb*(2:ℝ)^p)^p
    let Rt : ℕ → ℝ := Nat.rec sMix (fun _ r => 8*r)
    let loss (j : ℕ) := 4*Rt j*Real.exp (Cm*(1+At j)*2^16*(θ⁻¹)^15)
    let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^p*(3*Cq*HW)) (fun j h => h*(1+(2:ℝ)^p*(3*Cv*loss j)))
    let Rout (j : ℕ) := 2*(rUse*((dY+1)*(4*Rt j)+2)*Real.exp (At j))
    let Dκ := ∑ j ∈ range (p+1), (pullback*HJ j+HJ j)
    let rκ := 1+∑ j ∈ range (p+1), Rout j
    let V := 40*Q*U
    Dκ ≤ Real.exp ((272+10*Cm*(2:ℝ)^31)*Q^33*V) ∧ rκ ≤ Real.exp (24*Q*V) := by
  intro Q θ radius Hhom sMix Fb HW Rt loss HJ Rout Dκ rκ V
  have hU₀ := zero_le_one.trans hU
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hQ₀ := zero_le_one.trans hQ
  have hQp : (p:ℝ) ≤ Q := (show (p:ℝ) ≤ (N:ℝ) by exact_mod_cast hp).trans (le_add_of_nonneg_right zero_le_one)
  have hUQ := le_mul_of_one_le_left hU₀ hQ
  have hV : U ≤ V := by dsimp only [V]; nlinarith only [hUQ,hU₀]
  have hUp {i : ℝ} (hi : i ≤ 40*Q) : Real.exp (i*U) ≤ Real.exp V :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi hU₀)
  have hLift := Real.exp_le_exp.mpr hV
  have hmul {x y a b : ℝ} (hy : 0 ≤ y) (hx : x ≤ Real.exp a) (hy' : y ≤ Real.exp b) :
      x*y ≤ Real.exp (a+b) := by
    rw [Real.exp_add]
    exact mul_le_mul hx hy' hy (Real.exp_nonneg _)
  have hTwo : (2:ℝ) ≤ Real.exp U := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
  have hexp {j : ℝ} (hj : 0 ≤ j) : (1:ℝ) ≤ Real.exp (j*U) := Real.one_le_exp (mul_nonneg hj hU₀)
  have hadd {x y a : ℝ} (hx : x ≤ Real.exp a) (hy : y ≤ Real.exp a) : x+y ≤ Real.exp (a+U) := by
    rw [Real.exp_add]
    exact ((add_le_add hx hy).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hTwo (Real.exp_nonneg _))
  have hfixed (a : ℝ) (ha : 0 ≤ a) : a ≤ Real.exp (a*U) :=
    (le_mul_of_one_le_right ha hU).trans (by linarith only [Real.add_one_le_exp (a*U)])
  have hCost : 16*rUse*(1+3*Kf^2*Cq^2) ≤ Real.exp (25*U) := by
    have hK₂ := hmul hK hKU hKU
    have hq₂ := hmul hq hqU hqU
    have hMain := hmul (mul_nonneg hq hq) (hmul (mul_nonneg hK hK) (hfixed 3 (by norm_num)) hK₂) hq₂
    have hMain' : 3*(Kf*Kf)*(Cq*Cq) ≤ Real.exp (7*U) := hMain.trans_eq (congrArg Real.exp (by ring))
    have hTerm := hadd (hexp (by norm_num : (0:ℝ) ≤ 7)) hMain'
    have hRes := hmul (by positivity : 0 ≤ 1+3*(Kf*Kf)*(Cq*Cq)) (hmul hr.le (hfixed 16 (by norm_num)) hrU) hTerm
    simpa only [pow_two,show 16*U+U+(7*U+U)=25*U by ring] using hRes
  have hMax : max (max (16*rUse*(1+3*Kf^2*Cq^2)) rf) 0 ≤ Real.exp (25*U) :=
    max_le (max_le hCost (hrfU.trans (Real.exp_le_exp.mpr (by linarith only [hU₀])))) (Real.exp_nonneg _)
  have hAmp : 1+K₀*(6*CP*Cq₁) ≤ Real.exp (10*U) := by
    have hMain := hmul (by positivity : 0 ≤ 6*CP*Cq₁) hK₀U (hmul hq₁ (hmul hCP (hfixed 6 (by norm_num)) hCPU) hq₁U)
    have hMain' : K₀*(6*CP*Cq₁) ≤ Real.exp (9*U) := hMain.trans_eq (congrArg Real.exp (by ring))
    exact (hadd (hexp (by norm_num : (0:ℝ) ≤ 9)) hMain').trans_eq (congrArg Real.exp (by ring))
  have hRadius : radius ≤ Real.exp (36*U) := by
    dsimp only [radius]
    exact (hmul (by positivity) (hmul (le_max_right _ _) hTwo hMax) hAmp).trans_eq (congrArg Real.exp (by ring))
  have hMix : sMix ≤ Real.exp V := max_le (hrU.trans hLift)
    (max_le (hrfU.trans hLift) (hRadius.trans (hUp (by linarith only [hQ]))))
  have hSum := hadd (a := U) h₂U h₀U
  have hSum₀ : 0 ≤ H₂+H₀ := add_nonneg h₂ h₀
  have hH : Hhom ≤ Real.exp (11*U) := by
    dsimp only [Hhom]
    exact (hmul (by positivity) (hmul hK₀ hTwo hK₀U)
      (hmul hSum₀ (hmul hCP (hfixed 6 (by norm_num)) hCPU) hSum)).trans_eq (congrArg Real.exp (by ring))
  have hTwoPow : (2:ℝ)^p ≤ Real.exp ((p:ℝ)*U) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hTwo _
  have hFb : Fb ≤ Real.exp (((p:ℝ)+6)*U) := by
    exact (hmul (by positivity : 0 ≤ 3*Cp*(H₂+H₀)) hTwoPow
      (hmul hSum₀ (hmul hp₁ (hfixed 3 (by norm_num)) hpU) hSum)).trans_eq (congrArg Real.exp (by ring))
  have hFbase : Fb+Hhom ≤ Real.exp V := by
    have he : (p:ℝ)+6 ≤ 12*Q := by linarith only [hQp,hQ]
    have he' : (11:ℝ) ≤ 12*Q := by linarith only [hQ]
    apply (hadd (hFb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hU₀)))
      (hH.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he' hU₀)))).trans
    apply Real.exp_le_exp.mpr
    dsimp only [V]
    nlinarith only [hU₀,hUQ]
  exact transversePropagationArrayCosts_le_exp N p hp (hU.trans hV) hCm
    (hr.trans_le (le_max_left _ _)) hMix hr.le (hrU.trans hLift) hdY (hdYU.trans hLift)
    (by dsimp only [Fb,Hhom]; positivity) hFbase hq (hqU.trans hLift) hb (hbU.trans hLift)
    hv (hvU.trans hLift) (hPull.trans hLift) (fun j hj => (hA j hj).trans hV)

end ChaplyginBlowup.Acoustic
