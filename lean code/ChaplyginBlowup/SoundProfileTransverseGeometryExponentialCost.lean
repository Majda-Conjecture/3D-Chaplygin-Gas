import ChaplyginBlowup.SoundProfileTransverseArrayBudget
import ChaplyginBlowup.SoundProfileTransverseHistoryCost
import ChaplyginBlowup.SoundProfileTransverseForcingEnvelope
import ChaplyginBlowup.SoundProfileTransverseLabelBudget
import ChaplyginBlowup.SoundProfilePullbackExponentialCost
import ChaplyginBlowup.LeadingProfileFrameExponentialCost
import ChaplyginBlowup.LeadingProfileFrameGeometryCost

/-! One comparison for the exact transverse recurrence, with the finer
bound on its derivative exponent kept separately. -/

noncomputable section

open Finset
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 1600000 in
theorem closedTransverseGeometryArrayBudget_le_exp
    {Cg Cm T s w R Δ Jdet d a r H L Kh Lv Jprop frameNorm U U₁ UA H₂ H₀ rf : ℝ}
    (N p : ℕ) (hp : p ≤ N)
    (hU : 1 ≤ U) (ha : 0 ≤ a) (haU : 1+a ≤ UA) (hAU : UA ≤ U)
    (hCg : 0 ≤ Cg) (hCm : 0 ≤ Cm)
    (hs : 0 ≤ s) (hsT : s ≤ T) (hTU : T ≤ Real.exp U) (hw : 0 ≤ w) (hw' : w ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hΔ : 0 ≤ Δ) (hΔU : Δ ≤ Real.exp U) (hJ : 0 ≤ Jdet) (hJU : Jdet ≤ Real.exp U)
    (hd : 0 ≤ d) (hdU : d ≤ Real.exp U) (hr : 1 ≤ r) (hrU : r ≤ Real.exp U)
    (hH : 0 ≤ H) (hHU : H ≤ Real.exp U) (hL : 0 ≤ L) (hLU : L ≤ Real.exp U)
    (hLv : 0 ≤ Lv) (hLvU : Lv ≤ Real.exp U) (hJP : 0 ≤ Jprop) (hJPU : Jprop ≤ Real.exp U)
    (hF : 0 ≤ frameNorm) (hFU : frameNorm ≤ Real.exp U)
    (hGap : 0 < 1-Kh*(s/Real.pi)^2) (hGapU : (1-Kh*(s/Real.pi)^2)⁻¹ ≤ Real.exp U)
    (hUk : 0 ≤ U₁) (hH₂z : 0 ≤ H₂) (hH₂' : H₂ ≤ Real.exp (4*U+U₁))
    (hH₀z : 0 ≤ H₀) (hH₀' : H₀ ≤ Real.exp U₁)
    (hrfz : 0 ≤ rf) (hrf' : rf ≤ Real.exp U₁) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let Uframe := (180+15*Cg*(2:ℝ)^32)*Q^31*U
    let Ulabel := U₁+Uframe+40*U
    let V := 40*Q*Ulabel
    let C := closedTransverseGeometryArrayBudget Cg Cm T s w R Δ Jdet d a r H L θ Kh Lv Jprop frameNorm H₂ H₀ rf p
    C.1 ≤ Real.exp ((272+10*Cm*(2:ℝ)^31)*Q^33*V) ∧
      1+C.2.1 ≤ ((p:ℝ)+1)*(UA*Real.exp 1) ∧ C.2.2 ≤ Real.exp (24*Q*V) := by
  intro Q θ Uframe Ulabel V C
  let U₀ := 4*U
  let Kf := 1+H
  let q := p-1
  let A₀ := a+θ*(1+a)
  let AforceAt : ℕ → ℝ := Nat.rec A₀ (fun _ s => s+θ*(1+s))
  let Aforce := AforceAt q
  let Hq := frameNorm*H
  let rGram := 2*r*(1+3*Kf^2*Hq^2)
  let Ci := 2*Kf^2
  let Lp := max L (1+9*Ci*(6*Hq^2*((p:ℝ)+1)))
  let Qcap (k : ℕ) := Hq*profileTimeFactor Lp k
  let Icap (k : ℕ) := Ci*profileTimeFactor Lp k
  let Pcap (k : ℕ) := ∑ j ∈ range (k+1), 3*(Icap j*Qcap (k-j))
  let Bcap (k : ℕ) := 2*(∑ j ∈ range (k+1), 3*(Pcap j*Qcap (k-j)))
  let Acap (k : ℕ) := 3*H*H*((k:ℝ)+1)*profileTimeFactor L k
  let ρ := 2*max r rGram
  let cost (C : ℕ → ℝ) (o : ℕ) := ∑ j ∈ range (p+1),
    C j*ρ^(j+o)*Real.exp (Cg*(1+a)*(1+(↑(j+o):ℝ))^16*(θ⁻¹)^15)
  let Cq := cost (fun k => Hq*profileTimeFactor L k) 0
  let Cq₁ := cost (fun k => Hq*profileTimeFactor L k) 1
  let Cp := cost Pcap 0
  let Cb := cost Bcap 1
  let Cvel := cost Acap 0
  let A := max (a+θ*(1+a)) Aforce
  let rUse := max r ρ
  let coercivity := (1-Kh*(s/Real.pi)^2)/(Kf^2*(1+(s/Real.pi)*Lv)^2)
  let Amax := 2*Kf*(Hq*weight 1 a r)
  let Kbase := 2*Real.sqrt s*(1+Amax*((s/Real.pi)*Hq^2/coercivity))
  let D₀ := 1+Kbase*(Real.sqrt s*Amax)
  let K₀ := (1+Jprop)*max (max 1 D₀) (2*(Kbase*Real.sqrt s+(T-s)))
  let CP := 6*Kf^2*Cq
  let radius := 2*max (max (16*rUse*(1+3*Kf^2*Cq^2)) rf) 0*(1+K₀*(6*CP*Cq₁))
  let Hhom := 2*K₀*(6*CP*(H₂+H₀))
  let sMix := max rUse (max rf radius)
  let Fb := (2:ℝ)^p*(3*Cp*(H₂+H₀))
  let HW := (Fb+Hhom)*(1+3*Cb*(2:ℝ)^p)^p
  let A' : ℕ → ℝ := Nat.rec A (fun _ a => a+θ*(1+a))
  let R' : ℕ → ℝ := Nat.rec sMix (fun _ r => 8*r)
  let loss (j : ℕ) := 4*R' j*Real.exp (Cm*(1+A' j)*2^16*(θ⁻¹)^15)
  let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^p*(3*Cq*HW)) (fun j h => h*(1+(2:ℝ)^p*(3*Cvel*loss j)))
  let Rout (j : ℕ) := 2*(rUse*((d+1)*(4*R' j)+2)*Real.exp (A' j))
  let mul₂ := ((1+Δ/R)^(2*w)*Jdet)^(1/(2:ℝ≥0∞)).toReal
  let Dκ := ∑ j ∈ range (p+1), (mul₂*HJ j+HJ j)
  let Aκ := ∑ j ∈ range (p+1), A' j
  let rκ := 1+∑ j ∈ range (p+1), Rout j
  have hUpos := zero_le_one.trans hU
  have hpQ : (p:ℝ)+1 ≤ Q := add_le_add (by exact_mod_cast hp) le_rfl
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hQpos := zero_le_one.trans hQ
  have hθ : 0 ≤ θ := inv_nonneg.mpr (by positivity)
  have hθN : 2*Q*θ ≤ 1 := (mul_inv_cancel₀ (by positivity : 2*Q ≠ 0)).le
  have hθp : (2*((p:ℝ)+1))*θ ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpQ zero_le_two) hθ).trans hθN
  have haz : a ≤ U := by linarith only [haU,hAU]
  have hrz := zero_le_one.trans hr
  have hlog (b : ℝ) (hb : 0 ≤ b) : b ≤ Real.exp (b*U) :=
    (le_mul_of_one_le_right hb hU).trans (by linarith only [Real.add_one_le_exp (b*U)])
  have hmul {x y a b : ℝ} (hy : 0 ≤ y) (hx : x ≤ Real.exp a) (hy' : y ≤ Real.exp b) : x*y ≤ Real.exp (a+b) := by
    rw [Real.exp_add]
    exact mul_le_mul hx hy' hy (Real.exp_nonneg _)
  have hadd {x y a : ℝ} (hx : x ≤ Real.exp a) (hy : y ≤ Real.exp a) : x+y ≤ Real.exp (a+U) := by
    rw [Real.exp_add]
    exact ((add_le_add hx hy).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)) (Real.exp_nonneg _))
  have hQp : Q ≤ Q^31 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (by decide : 1 ≤ 31)
  have hQ31 := hQ.trans hQp
  have hAforce : (1+a)*Real.exp 1 ≤ U₀ := by
    have hThree : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h' : (1+a)*Real.exp 1 ≤ U*3 := by
      exact mul_le_mul (haU.trans hAU) hThree (Real.exp_nonneg _) hUpos
    exact h'.trans (by dsimp only [U₀]; linarith only [hUpos])
  have hHist : 0 ≤ K₀ ∧ K₀ ≤ Real.exp (37*U) :=
    transverseHistoryAmplifier_le_exp hU hs hsT hTU hH hHU hF hFU haz hrz hrU hLv hLvU hJP hJPU hGap hGapU
  have hFrame := closedProfileFrameWordCosts_le_exp_at_time_grade N p hp hU hCg haz hrz hrU hH hHU hL hLU hF hFU
  have hFrame₀ := closedProfileFrameWordCosts_nonneg (Cs := Cg) (A := a) (θ := θ) p hrz hH hL hF
  let BF := (160+15*Cg*(2:ℝ)^32)*Q^31*U
  have hCO : Cq ≤ Real.exp BF ∧ Cp ≤ Real.exp BF ∧ Cb ≤ Real.exp BF ∧ Cvel ≤ Real.exp BF ∧ Cq₁ ≤ Real.exp BF := hFrame
  have hCO₀ : 0 ≤ Cq ∧ 0 ≤ Cp ∧ 0 ≤ Cb ∧ 0 ≤ Cvel := hFrame₀
  have hρz : 0 ≤ ρ := mul_nonneg zero_le_two (hrz.trans (le_max_left _ _))
  have hCq₁z : 0 ≤ Cq₁ := sum_nonneg (fun j _ => mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg hF hH) (profileTimeFactor_nonneg hL j)) (pow_nonneg hρz _)) (Real.exp_nonneg _))
  have hKf : Kf ≤ Real.exp (2*U) :=
    (hadd (Real.one_le_exp hUpos) hHU).trans_eq (congrArg Real.exp (by ring))
  have hKfz : 0 ≤ Kf := by dsimp only [Kf]; positivity
  have hCPz : 0 ≤ CP := by dsimp only [CP]; exact mul_nonneg (by positivity) hCO₀.1
  have hCP' : CP ≤ Real.exp (BF+10*U) := by
    have hK₂ : Kf^2 ≤ Real.exp (4*U) := by
      rw [pow_two]
      exact (hmul hKfz hKf hKf).trans_eq (congrArg Real.exp (by ring))
    exact (hmul hCO₀.1 (hmul (sq_nonneg _) (hlog 6 (by norm_num)) hK₂) hCO.1).trans_eq
      (congrArg Real.exp (by ring))
  have hHr : rUse ≤ Real.exp (15*U) := max_le
    (hrU.trans (Real.exp_le_exp.mpr (by linarith only [hUpos])))
    (closedProfileFrameWordRadius_le_exp hU hrz hrU hH hHU hF hFU)
  have hAr (j : ℕ) : 0 ≤ AforceAt j := by
    induction j with
    | zero => change 0 ≤ A₀; dsimp only [A₀]; positivity
    | succ j ih => change 0 ≤ AforceAt j+θ*(1+AforceAt j); positivity
  have hA' (j : ℕ) : 0 ≤ A' j := by
    induction j with
    | zero => exact (hAr 0).trans (le_max_left _ _)
    | succ j ih => change 0 ≤ A' j+θ*(1+A' j); positivity
  have hAk : 1+Aκ ≤ ((p:ℝ)+1)*((1+a)*Real.exp 1) :=
    transverseProfileExponentSum_le ha hθ (Nat.sub_le p 1) hθp
  have hOutA : 1+Aκ ≤ ((p:ℝ)+1)*(UA*Real.exp 1) := hAk.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haU (Real.exp_nonneg _)) (by positivity))
  have hFrameBudget : BF+10*U ≤ Uframe := by
    have hz : U ≤ Q^31*U := le_mul_of_one_le_left hUpos hQ31
    calc
      BF+10*U ≤ BF+20*(Q^31*U) := add_le_add le_rfl
        (mul_le_mul (by norm_num : (10:ℝ) ≤ 20) hz hUpos (by norm_num))
      _ = Uframe := by dsimp only [BF,Uframe]; ring
  have hFrameU : 0 ≤ Uframe := by dsimp only [Uframe]; positivity
  have hLab {c : ℝ} (hc : c ≤ 40*U) : c ≤ Ulabel := by dsimp only [Ulabel]; linarith only [hc,hUk,hFrameU]
  have hLab₁ : U₁+4*U ≤ Ulabel := by dsimp only [Ulabel]; linarith only [hUpos,hFrameU]
  have hLabF : BF+10*U ≤ Ulabel := hFrameBudget.trans (by dsimp only [Ulabel]; linarith only [hUk,hUpos])
  have hLabB : BF ≤ Ulabel := (le_add_of_nonneg_right (by positivity : 0 ≤ 10*U)).trans hLabF
  have hUlabel : 1 ≤ Ulabel := hU.trans (hLab (by linarith only [hUpos]))
  have hAp (j : ℕ) (hj : j ≤ p) : 1+A' j ≤ Ulabel := by
    have h := single_le_sum (f := A') (fun i _ => hA' i) (mem_range.mpr (Nat.lt_succ_of_le hj))
    have hAx := (add_le_add le_rfl h).trans hAk
    have hPay := mul_le_mul hpQ hAforce (mul_nonneg (by positivity) (Real.exp_nonneg _)) hQpos
    have hQlog : (4:ℝ)*Q*U ≤ Uframe := by
      have hfac : 4 ≤ 180+15*Cg*(2:ℝ)^32 := (by norm_num : (4:ℝ) ≤ 180).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hCg) (by norm_num)))
      exact mul_le_mul_of_nonneg_right (mul_le_mul hfac hQp hQpos (by positivity)) hUpos
    exact hAx.trans (hPay.trans ((show Q*U₀ ≤ Uframe by dsimp only [U₀]; convert hQlog using 1 <;> ring).trans
      (by dsimp only [Ulabel]; linarith only [hUk,hUpos])))
  obtain ⟨hDone,hRadius⟩ := transverseLabelArrayCosts_le_exp (At := A') (Cm := Cm) (rUse := rUse)
    (rf := rf) (Kf := Kf) (K₀ := K₀) (CP := CP) (Cq := Cq) (Cq₁ := Cq₁) (Cp := Cp) (Cb := Cb)
    (Cv := Cvel) (H₂ := H₂) (H₀ := H₀) (pullback := mul₂) (dY := d) N p hp hUlabel hCm
    (zero_lt_one.trans_le (hr.trans (le_max_left _ _))) (hHr.trans (Real.exp_le_exp.mpr (hLab (by linarith only [hUpos]))))
    hrfz (hrf'.trans (Real.exp_le_exp.mpr (by linarith only [hLab₁,hUpos])))
    hKfz (hKf.trans (Real.exp_le_exp.mpr (hLab (by linarith only [hUpos])))) hHist.1
    (hHist.2.trans (Real.exp_le_exp.mpr (hLab (by linarith only [hUpos]))))
    hCPz (hCP'.trans (Real.exp_le_exp.mpr hLabF)) hCO₀.1 (hCO.1.trans (Real.exp_le_exp.mpr hLabB))
    hCq₁z (hCO.2.2.2.2.trans (Real.exp_le_exp.mpr hLabB))
    hCO₀.2.1 (hCO.2.1.trans (Real.exp_le_exp.mpr hLabB)) hCO₀.2.2.1 (hCO.2.2.1.trans (Real.exp_le_exp.mpr hLabB))
    hCO₀.2.2.2 (hCO.2.2.2.1.trans (Real.exp_le_exp.mpr hLabB)) hH₂z
    (hH₂'.trans (Real.exp_le_exp.mpr (by linarith only [hLab₁]))) hH₀z
    (hH₀'.trans (Real.exp_le_exp.mpr (by linarith only [hLab₁,hUpos])))
    ((profilePullbackWeightDistortion_le_exp hU hR hΔ hΔU hJ hJU hw hw').trans
      (Real.exp_le_exp.mpr (hLab (by linarith only [hUpos])))) hd
      (hdU.trans (Real.exp_le_exp.mpr (hLab (by linarith only [hUpos])))) hAp
  have hOut : Dκ ≤ Real.exp ((272+10*Cm*(2:ℝ)^31)*Q^33*V) ∧
      1+Aκ ≤ ((p:ℝ)+1)*(UA*Real.exp 1) ∧ rκ ≤ Real.exp (24*Q*V) := ⟨hDone,hOutA,hRadius⟩
  exact hOut

end ChaplyginBlowup.Acoustic
