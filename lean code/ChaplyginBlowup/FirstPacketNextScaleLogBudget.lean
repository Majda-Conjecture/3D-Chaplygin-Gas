import ChaplyginBlowup.OuterUniformTailBudget

/-! The logarithmic radius, state and distortion expenses of the corrected
first packet in the scale of the following outer layer. -/

noncomputable section
namespace ChaplyginBlowup.Seed
open Acoustic

theorem first_packet_next_scale_log_budget {z T R Bstate Bflow : ℝ}
    (hz : 0 ≤ z) (hT : 0 ≤ T) (hR : 1 ≤ R) (hTR : T ≤ R)
    (paid : R ≤ Real.exp (z^(3/2:ℝ)/4)) (hBs : 0 ≤ Bstate) (hBf : 0 ≤ Bflow) :
    let G := 1+Real.log (outerLayerFrequency z 0)
    let y := outerFastScale z 1
    max 0 (Bstate*G)+max 0 (Bflow*G)+Real.log (1+T)+Real.log R ≤
      (Bstate+Bflow+3)*(1+y^(3/4:ℝ)) := by
  intro G y
  let e := z^(3/2:ℝ)
  have he : 0 ≤ e := Real.rpow_nonneg hz _
  have gauge : G = 1+e := congrArg (fun a : ℝ => 1+a) (Real.log_exp e)
  have oneG : 1 ≤ G := by rw [gauge]; linarith only [he]
  have nextScale : y^(3/4:ℝ) = e := by
    change (z^2)^(3/4:ℝ) = z^(3/2:ℝ)
    rw [← Real.rpow_natCast,← Real.rpow_mul hz]
    norm_num
  have radius : Real.log R ≤ e/4 :=
    (Real.log_le_log (zero_lt_one.trans_le hR) paid).trans_eq (Real.log_exp _)
  have clock : Real.log (1+T) ≤ Real.log 2+Real.log R := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (zero_lt_one.trans_le hR).ne']
    exact Real.log_le_log (by linarith only [hT]) (by linarith only [hR,hTR])
  have logTwo : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [nextScale,← gauge,max_eq_right (mul_nonneg hBs (zero_le_one.trans oneG)),
    max_eq_right (mul_nonneg hBf (zero_le_one.trans oneG))]
  linarith only [radius,clock,logTwo,gauge,he]

end ChaplyginBlowup.Seed
