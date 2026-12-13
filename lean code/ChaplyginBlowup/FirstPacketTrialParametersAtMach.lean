import ChaplyginBlowup.FirstOuterPacketMeanRadiusAtMach
import ChaplyginBlowup.FirstPacketNewtonFrequencyPayments

/-! Choose the old inverse budget before selecting Mach. The same radius
and physical time window are then used by the finite profile and the
Newton correction in §5.3. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

open Acoustic

theorem eventually_first_packet_trial_parameters_at_mach
    {Rm L B Bparent C Cinv Cmass ε : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ D : ℝ, Bparent ≤ D ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let Gparent := 1 + (1 + Rm)*Real.log (X^L)
      let Pparent := Real.exp (D*Gparent)
      let Rprev := μ⁻¹*X^(9034:ℕ)
      let Rmean := max Rprev (Pparent^45)
      let freq := outerLayerFrequency z 0
      let Yquarter := Real.exp (z^(3/2:ℝ)/4)
      let Y := Real.exp (B*(1 + Real.log freq))
      1 ≤ Gparent →
      1 ≤ freq ∧ 1 ≤ Rprev ∧ 1 ≤ Rmean ∧ Yquarter^4 = freq ∧
      μ⁻¹ ≤ Yquarter ∧ 12/freq ≤ ε ∧ 8/Yquarter ≤ ε ∧
      ε⁻¹ ≤ Y ∧ Yquarter ≤ Y ∧
      1 + ((5:ℝ)/4-1)⁻¹ + (1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ) ≤ Y ∧
      ∀ {T P₀ : ℝ}, 0 < T → 1+T+T⁻¹ ≤ Pparent →
        Pparent^2 ≤ P₀ → P₀^276 ≤ Yquarter →
        16 ≤ P₀ ∧ T ≤ P₀ ∧ C ≤ P₀ ∧ Cinv ≤ P₀ ∧
        Cmass ≤ P₀ ∧ Rprev ≤ P₀^276 ∧ Rmean ≤ P₀^276 ∧ T⁻¹ ≤ Y := by
  let M := max 4 (max C (max Cinv Cmass))
  let required := max Bparent (1 + Real.log M)
  have hM : (4:ℝ) ≤ M := le_max_left _ _
  have hMpos : 0 < M := (by norm_num : (0:ℝ) < 4).trans_le hM
  have hMlog : 0 ≤ Real.log M := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 4).trans hM)
  have hRequired : 0 ≤ required :=
    (add_nonneg zero_le_one hMlog).trans (le_max_right _ _)
  obtain ⟨D, _, hD, radii⟩ := eventually_first_packet_mean_radius_at_mach hRm hL hRequired hε
  have frequency := eventually_first_packet_newton_frequency_payments
    (E := 1) (mul_pos hRm (zero_lt_one.trans_le hL)) hB hε
  refine ⟨D, (le_max_left _ _).trans hD, ?_⟩
  filter_upwards [radii, frequency] with μ radius payment
  intro X z Gparent Pparent Rprev Rmean freq Yquarter Y hG
  obtain ⟨hP, hCost, hR, hPrevMean, _, hPrev, hMean, _, hPower, hResid, hQuarter⟩ := radius
  obtain ⟨_, hf, _, _, _, _, hμ, _, _, _, hεinv, hYquarter, hWeight, _⟩ := payment
  have hRmean : 1 ≤ Rmean := hR.trans hPrevMean
  refine ⟨hf, hR, hRmean, hPower, hμ, hResid, hQuarter, hεinv, hYquarter, hWeight, ?_⟩
  intro T P₀ hT hClock hBase hQuarterCap
  have paid : M ≤ Pparent := calc
    _ = Real.exp (Real.log M) := (Real.exp_log hMpos).symm
    _ ≤ Real.exp (required*Gparent) := by
      apply Real.exp_le_exp.mpr
      exact ((le_add_of_nonneg_left zero_le_one).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right hRequired hG)
    _ ≤ _ := hCost
  have hFour : 4 ≤ Pparent := hM.trans paid
  have hParent1 : 1 ≤ Pparent := one_le_two.trans hP
  have hParentPow : Pparent ≤ Pparent^2 := le_self_pow₀ hParent1 (by decide : (2:ℕ) ≠ 0)
  have hPP : Pparent ≤ P₀ := hParentPow.trans hBase
  have hSixteen : 16 ≤ P₀ := (by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hFour 2
    norm_num at h
    exact h : 16 ≤ Pparent^2).trans hBase
  have hP₀ : 1 ≤ P₀ := hParent1.trans hPP
  have hpowers : (Pparent^2)^39 ≤ P₀^276 :=
    (pow_le_pow_left₀ (sq_nonneg _) hBase 39).trans (pow_le_pow_right₀ hP₀ (by decide))
  have hP₀Pow : P₀ ≤ P₀^276 := le_self_pow₀ hP₀ (by decide : (276:ℕ) ≠ 0)
  have hPtoY : Pparent ≤ Y :=
    hPP.trans (hP₀Pow.trans (hQuarterCap.trans hYquarter))
  have hTle : T ≤ Pparent := by
    have hi := inv_pos.mpr hT
    linarith only [hi, hClock]
  have hInvT : T⁻¹ ≤ Pparent := by linarith only [hT, hClock]
  have hMtoP : M ≤ P₀ := paid.trans hPP
  exact ⟨hSixteen, hTle.trans hPP,
    ((le_max_left _ _).trans (le_max_right _ _)).trans hMtoP,
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hMtoP,
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hMtoP,
    hPrev.trans hpowers, hMean.trans hpowers, hInvT.trans hPtoY⟩

end ChaplyginBlowup.Seed
