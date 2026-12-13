import ChaplyginBlowup.FirstPacketTrialParametersAtMach
import ChaplyginBlowup.PreparedPacketTrialLowParameter
import ChaplyginBlowup.FirstPacketActualParentLowParameter
import ChaplyginBlowup.SeedHessianReserveAtMach

/-! Pay the first packet's actual low parameter before constructing a physical
representative. The parent clock, curvature reserve and correction radius all
use the same Mach number and time window. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem exists_first_packet_trial_payments_for_selected_parameter
    {Rm L B Bparent C Cinv Cmass Ch ε η : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hB : 1 ≤ B) (hCh : 0 ≤ Ch)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ D : ℝ, Bparent ≤ D ∧ 1 ≤ D ∧ ∀ E : ℝ, 1 ≤ E →
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let Gparent := 1+(1+Rm)*Real.log (X^L)
      let Pparent := Real.exp (D*Gparent)
      let Rprev := μ⁻¹*X^(9034:ℕ)
      let Rmean := max Rprev (Pparent^45)
      let freq := outerLayerFrequency z 0
      let Yquarter := Real.exp (z^(3/2:ℝ)/4)
      let Y := Real.exp (B*(1+Real.log freq))
      let P₀ := 4*max (Pparent^2) (Real.exp (E*z))
      ∀ {T : ℝ}, 0 < T → T ≤ 6*X^(-(498:ℝ))/μ → 1+T+T⁻¹ ≤ Pparent →
      (1 ≤ freq ∧ 1 ≤ Rprev ∧ 1 ≤ Rmean ∧ 2 ≤ Yquarter ∧ Yquarter^4 = freq ∧
        μ⁻¹ ≤ Yquarter ∧ T ≤ Yquarter ∧ 12/freq ≤ η ∧ 8/Yquarter ≤ η ∧
        (Ch*μ^2)*T^2/Real.pi^2 ≤ 1/16) ∧
      (16 ≤ P₀ ∧ T ≤ P₀ ∧ C ≤ P₀ ∧ Cinv ≤ P₀ ∧ η⁻¹ ≤ P₀ ∧ Cmass ≤ P₀ ∧
        Rprev ≤ P₀^276 ∧ Rmean ≤ P₀^276 ∧ P₀^276 ≤ Yquarter ∧ T⁻¹ ≤ Y ∧ ε⁻¹ ≤ Y ∧
        1+((5:ℝ)/4-1)⁻¹+(1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ) ≤ Y) := by
  have selection := eventually_first_packet_trial_parameters_at_mach
    (Bparent := max 1 Bparent) (C := max C η⁻¹) (Cinv := Cinv) (Cmass := Cmass)
    hRm hL hB (lt_min hε hη)
  rcases selection with ⟨D,hDlower,pay⟩
  have hD : 1 ≤ D := (le_max_left _ _).trans hDlower
  refine ⟨D,(le_max_right _ _).trans hDlower,hD,?_⟩
  intro E hE
  let A := 1+4*(1+Rm)*L
  let Ecap := max E (D*A)
  have machExponent := mul_pos hRm (zero_lt_one.trans_le hL)
  filter_upwards [pay,
    eventually_outer_quarter_frequency_pays_mach_and_fixed_cost machExponent hη (276*(2*Ecap+2)),
    eventually_seed_hessian_reserve_at_mach (C := 4*Ch) machExponent (by positivity),
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) machExponent)).eventually
      (eventually_ge_atTop (1:ℝ))] with μ prices big reserve hX
  intro X z Gparent Pparent Rprev Rmean freq Yquarter Y P₀ T hT window clock
  have hz : 1 ≤ z := Real.one_le_rpow hX (by norm_num)
  have frame : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hX)]
    norm_num [X]
  have hG : 1 ≤ Gparent := le_add_of_nonneg_right (mul_nonneg (by linarith only [hRm])
    (Real.log_nonneg (Real.one_le_rpow hX (zero_le_one.trans hL))))
  have hParent : 2 ≤ Pparent := (show (2:ℝ) ≤ Real.exp 1 by
    linarith only [Real.add_one_le_exp (1:ℝ)]).trans
      (Real.exp_le_exp.mpr (one_le_mul_of_one_le_of_one_le hD hG))
  have cap : Pparent ≤ Real.exp (Ecap*z) := by
    apply Real.exp_le_exp.mpr
    calc
      D*Gparent ≤ D*(A*z) := mul_le_mul_of_nonneg_left
        (first_packet_logarithmic_scale_le hRm.le (zero_le_one.trans hL) hz frame) (zero_le_one.trans hD)
      _ = (D*A)*z := (mul_assoc _ _ _).symm
      _ ≤ Ecap*z := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hz)
  have larger := preparedPacket_trialParameter_of_parent_and_leading_caps hParent
    (zero_le_one.trans (hE.trans (le_max_left E (D*A)))) hz cap (big 0).2.2.2.2.2
  have pNonneg : 0 ≤ P₀ := mul_nonneg (by norm_num) ((sq_nonneg Pparent).trans (le_max_left _ _))
  have pCompare : P₀ ≤ 4*max (Pparent^2) (Real.exp (Ecap*z)) :=
    mul_le_mul_of_nonneg_left (max_le_max_left _ (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hz)))) (by norm_num)
  have pPaid : P₀^276 ≤ Yquarter :=
    (pow_le_pow_left₀ pNonneg pCompare 276).trans larger.2.2.2.1
  have pBase : Pparent^2 ≤ P₀ := (le_max_left _ _).trans
    (le_mul_of_one_le_left ((sq_nonneg Pparent).trans (le_max_left _ _)) (by norm_num : (1:ℝ) ≤ 4))
  rcases prices hG with ⟨hf,hPrev,hMean,scale,machPay,smallFreq,smallQuarter,smallInv,_quarterY,weight,finish⟩
  have bounds := finish hT clock pBase pPaid
  rcases bounds with ⟨hP₀,timeCap,fixedCap,inverseCap,massCap,prevRadius,meanRadius,invTime⟩
  have pQuarter : P₀ ≤ Yquarter := (le_self_pow₀
    ((by norm_num : (1:ℝ) ≤ 16).trans hP₀) (by decide : (276:ℕ) ≠ 0)).trans pPaid
  have hessTime : (Ch*μ^2)*T^2/Real.pi^2 ≤ 1/16 := by
    apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith only [reserve hT.le window]
  exact ⟨⟨hf,hPrev,hMean,((by norm_num : (2:ℝ) ≤ 16).trans hP₀).trans pQuarter,scale,machPay,
    timeCap.trans pQuarter,smallFreq.trans (min_le_right _ _),smallQuarter.trans (min_le_right _ _),hessTime⟩,
    hP₀,timeCap,(le_max_left _ _).trans fixedCap,inverseCap,(le_max_right _ _).trans fixedCap,massCap,
    prevRadius,meanRadius,pPaid,invTime,(inv_anti₀ (lt_min hε hη) (min_le_left _ _)).trans smallInv,weight⟩

end ChaplyginBlowup.Seed
