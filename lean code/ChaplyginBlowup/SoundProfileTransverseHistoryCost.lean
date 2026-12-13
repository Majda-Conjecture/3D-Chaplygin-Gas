import ChaplyginBlowup.SoundProfileRecurrenceExponentialCost
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds

/-! Pay the same two-endpoint history inverse and forward continuation
constant. The inverse of the coercivity gap is charged explicitly. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 8500000 in
theorem transverseHistoryAmplifier_le_exp {T s H frameNorm A r Lv Jprop Kh U : ℝ}
    (hU : 1 ≤ U) (hs : 0 ≤ s) (hsT : s ≤ T) (hT : T ≤ Real.exp U)
    (hH : 0 ≤ H) (hHU : H ≤ Real.exp U) (hF : 0 ≤ frameNorm) (hFU : frameNorm ≤ Real.exp U)
    (hA : A ≤ U) (hr : 0 ≤ r) (hrU : r ≤ Real.exp U)
    (hLv : 0 ≤ Lv) (hLvU : Lv ≤ Real.exp U) (hJP : 0 ≤ Jprop) (hJPU : Jprop ≤ Real.exp U)
    (hGap : 0 < 1-Kh*(s/Real.pi)^2) (hGapInv : (1-Kh*(s/Real.pi)^2)⁻¹ ≤ Real.exp U) :
    let Kf := 1+H
    let Hq := frameNorm*H
    let coercivity := (1-Kh*(s/Real.pi)^2)/(Kf^2*(1+(s/Real.pi)*Lv)^2)
    let Amax := 2*Kf*(Hq*weight 1 A r)
    let Kbase := 2*Real.sqrt s*(1+Amax*((s/Real.pi)*Hq^2/coercivity))
    let D₀ := 1+Kbase*(Real.sqrt s*Amax)
    let K₀ := (1+Jprop)*max (max 1 D₀) (2*(Kbase*Real.sqrt s+(T-s)))
    0 ≤ K₀ ∧ K₀ ≤ Real.exp (37*U) := by
  intro Kf Hq coercivity Amax Kbase D₀ K₀
  have hU₀ := zero_le_one.trans hU
  have hE : 1 ≤ Real.exp U := Real.one_le_exp hU₀
  have hTwo := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
  have hmul {x y a b : ℝ} (hy : 0 ≤ y) (hx : x ≤ Real.exp (a*U)) (hy' : y ≤ Real.exp (b*U)) :
      x*y ≤ Real.exp ((a+b)*U) := by
    rw [add_mul,Real.exp_add]
    exact mul_le_mul hx hy' hy (Real.exp_nonneg _)
  have hadd {x y a : ℝ} (hx : x ≤ Real.exp (a*U)) (hy : y ≤ Real.exp (a*U)) :
      x+y ≤ Real.exp ((a+1)*U) := by
    rw [add_mul,one_mul,Real.exp_add]
    exact ((add_le_add hx hy).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hTwo (Real.exp_nonneg _))
  have hmono {a b : ℝ} (h : a ≤ b) : Real.exp (a*U) ≤ Real.exp (b*U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hU₀)
  have hKf₀ : 0 < Kf := by dsimp only [Kf]; positivity
  have hKf : Kf ≤ Real.exp (2*U) := by
    simpa only [Kf,show (1:ℝ)+1 = 2 by norm_num] using
      hadd (a := 1) (by simpa only [one_mul] using hE) (by simpa only [one_mul] using hHU)
  have hHq₀ : 0 ≤ Hq := mul_nonneg hF hH
  have hHq : Hq ≤ Real.exp (2*U) := by
    rw [two_mul,Real.exp_add]
    exact mul_le_mul hFU hHU hH (Real.exp_nonneg _)
  have hs' : s ≤ Real.exp U := hsT.trans hT
  have hpi : 1 ≤ Real.pi := (by norm_num : (1:ℝ)≤3).trans Real.pi_gt_three.le
  have hDiv₀ : 0 ≤ s/Real.pi := div_nonneg hs Real.pi_pos.le
  have hDiv : s/Real.pi ≤ Real.exp U := (div_le_self hs hpi).trans hs'
  have hSq : Real.sqrt s ≤ Real.exp U := by
    apply (Real.sqrt_le_sqrt hs').trans
    apply (Real.sqrt_le_iff).mpr
    exact ⟨Real.exp_nonneg _,by nlinarith only [mul_le_mul_of_nonneg_right hE (Real.exp_nonneg U)]⟩
  let G := 1+(s/Real.pi)*Lv
  have hG₀ : 0 < G := by dsimp only [G]; positivity
  have hG₂ : (s/Real.pi)*Lv ≤ Real.exp (2*U) := by
    rw [two_mul,Real.exp_add]
    exact mul_le_mul hDiv hLvU hLv (Real.exp_nonneg _)
  have hG : G ≤ Real.exp (3*U) := by
    simpa only [show (2:ℝ)+1 = 3 by norm_num] using hadd
      (Real.one_le_exp (by positivity : 0 ≤ 2*U)) hG₂
  have hCo₀ : 0 < coercivity := div_pos hGap (mul_pos (sq_pos_of_pos hKf₀) (sq_pos_of_pos hG₀))
  have hCoInv : coercivity⁻¹ ≤ Real.exp (11*U) := by
    have hK := pow_le_pow_left₀ hKf₀.le hKf 2
    have hN := pow_le_pow_left₀ hG₀.le hG 2
    rw [← Real.exp_nat_mul] at hK hN
    have hK' : Kf^2 ≤ Real.exp (4*U) := hK.trans_eq (congrArg Real.exp (by push_cast; ring))
    have hN' : G^2 ≤ Real.exp (6*U) := hN.trans_eq (congrArg Real.exp (by push_cast; ring))
    change ((1-Kh*(s/Real.pi)^2)/(Kf^2*G^2))⁻¹ ≤ _
    rw [inv_div,div_eq_mul_inv]
    exact (hmul (inv_nonneg.mpr hGap.le) (hmul (sq_nonneg _) hK' hN')
      (by simpa only [one_mul] using hGapInv : _ ≤ Real.exp (1*U))).trans_eq (congrArg Real.exp (by ring))
  have hWeightEq : weight 1 A r = r*Real.exp A := by norm_num [weight]
  have hWeight₀ : 0 ≤ weight 1 A r := by rw [hWeightEq]; positivity
  have hWeight : weight 1 A r ≤ Real.exp (2*U) := by
    rw [hWeightEq,two_mul,Real.exp_add]
    exact mul_le_mul hrU (Real.exp_le_exp.mpr hA) (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hAm₀ : 0 ≤ Amax := by dsimp only [Amax]; positivity
  have hAm : Amax ≤ Real.exp (7*U) := by
    dsimp only [Amax]
    exact (hmul (mul_nonneg hHq₀ hWeight₀)
      (hmul hKf₀.le (by simpa only [one_mul] using hTwo : _ ≤ Real.exp (1*U)) hKf)
      (hmul hWeight₀ hHq hWeight)).trans_eq (congrArg Real.exp (by ring))
  have hQuot₀ : 0 ≤ (s/Real.pi)*Hq^2/coercivity := div_nonneg (mul_nonneg hDiv₀ (sq_nonneg _)) hCo₀.le
  have hQuot : (s/Real.pi)*Hq^2/coercivity ≤ Real.exp (16*U) := by
    have hS := pow_le_pow_left₀ hHq₀ hHq 2
    rw [← Real.exp_nat_mul] at hS
    have hS' : Hq^2 ≤ Real.exp (4*U) := hS.trans_eq (congrArg Real.exp (by push_cast; ring))
    rw [div_eq_mul_inv]
    exact (hmul (inv_nonneg.mpr hCo₀.le) (hmul (sq_nonneg _)
      (by simpa only [one_mul] using hDiv : _ ≤ Real.exp (1*U)) hS') hCoInv).trans_eq
        (congrArg Real.exp (by ring))
  have hKbase₀ : 0 ≤ Kbase := by dsimp only [Kbase]; positivity
  have hKbase : Kbase ≤ Real.exp (26*U) := by
    have hMain := hmul hQuot₀ hAm hQuot
    have hPlus := hadd (Real.one_le_exp (by positivity : 0 ≤ (7+16)*U)) hMain
    dsimp only [Kbase]
    exact (hmul (by positivity) (hmul (Real.sqrt_nonneg _)
      (by simpa only [one_mul] using hTwo : _ ≤ Real.exp (1*U))
      (by simpa only [one_mul] using hSq : _ ≤ Real.exp (1*U))) hPlus).trans_eq (congrArg Real.exp (by ring))
  have hD₀ : D₀ ≤ Real.exp (35*U) := by
    have hTail := hmul (mul_nonneg (Real.sqrt_nonneg _) hAm₀) hKbase
      (hmul hAm₀ (by simpa only [one_mul] using hSq : _ ≤ Real.exp (1*U)) hAm)
    exact (hadd (Real.one_le_exp (by positivity : 0 ≤ (26+(1+7))*U)) hTail).trans_eq (congrArg Real.exp (by ring))
  have hForward : 2*(Kbase*Real.sqrt s+(T-s)) ≤ Real.exp (29*U) := by
    have hSum := hadd (hmul (Real.sqrt_nonneg _) hKbase
      (by simpa only [one_mul] using hSq : _ ≤ Real.exp (1*U)))
      (((sub_le_self T hs).trans hT).trans (by simpa only [one_mul] using hmono (show (1:ℝ) ≤ 26+1 by norm_num)))
    exact (hmul (add_nonneg (mul_nonneg hKbase₀ (Real.sqrt_nonneg _)) (sub_nonneg.mpr hsT))
      (by simpa only [one_mul] using hTwo : _ ≤ Real.exp (1*U)) hSum).trans_eq (congrArg Real.exp (by ring))
  have hMax : max (max 1 D₀) (2*(Kbase*Real.sqrt s+(T-s))) ≤ Real.exp (35*U) :=
    max_le (max_le (Real.one_le_exp (by positivity)) hD₀) (hForward.trans (hmono (by norm_num)))
  have hJ := hadd (a := 1) (by simpa only [one_mul] using hE) (by simpa only [one_mul] using hJPU)
  refine ⟨mul_nonneg (by positivity) ((zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _)),?_⟩
  exact (hmul (le_trans (zero_le_one.trans (le_max_left _ _)) (le_max_left _ _)) hJ hMax).trans_eq
    (congrArg Real.exp (by ring))

end ChaplyginBlowup.Acoustic
