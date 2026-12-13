import ChaplyginBlowup.SoundProfileFiniteMeanStepExponentialCost
import ChaplyginBlowup.SoundProfileLongitudinalAfterTransverseCost
import ChaplyginBlowup.SoundProfileStepCommonLogBudget

/-! The estimates of the exact numerical receipts of one finite profile step.
The mean is paid before the transverse source and both are paid before the
longitudinal source. Earlier arrays and the incoming time slot are shared. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 5500000 in
theorem closedActualFiniteProfileStepCosts_le_exp
    (Cs Cd Ce Csound Cgraph Cmix Cslow Ctransport Cforce aWt : ℝ) (bLin dHigh : ℕ)
    (hCs : 0 ≤ Cs) (hCd : 0 ≤ Cd) (hCe : 0 ≤ Ce) (hSound : 0 ≤ Csound)
    (hGraph : 0 ≤ Cgraph) (hMix : 0 ≤ Cmix) (hSlow : 0 ≤ Cslow)
    (hTransport : 0 ≤ Ctransport) (hForce : 0 ≤ Cforce) :
    ∃ Clog Cder : ℝ, 1 ≤ Clog ∧ 1 ≤ Cder ∧
    ∀ {T s Plo R Δ Jdet dY A r H L ρpos Dpos Δinv Jinv Peak Kh Lv Jprop frameNorm
      dSound Bc U UA : ℝ} {m₀ : Space} (N n q : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) (hqN : q ≤ N)
      (hU : 1 ≤ UA) (hAU : UA ≤ U) (hA₀ : 0 ≤ A) (hA : 1+A ≤ UA)
      (hPlo : 1 ≤ Plo) (hPloU : Real.log Plo ≤ UA)
      (hs : 0 ≤ s) (hsT : s ≤ T) (hT : T ≤ Real.exp U)
      (hWt : 0 ≤ aWt) (hWt' : aWt ≤ (3:ℝ)/2) (hR : 1 ≤ R)
      (hΔ₀ : 0 ≤ Δ) (hΔ : Δ ≤ Real.exp U) (hJ₀ : 0 ≤ Jdet) (hJ : Jdet ≤ Real.exp U)
      (hΔi₀ : 0 ≤ Δinv) (hΔi : Δinv ≤ Real.exp U) (hJi₀ : 0 ≤ Jinv) (hJi : Jinv ≤ Real.exp U)
      (hdY₀ : 0 ≤ dY) (hdY : dY ≤ Real.exp U) (hr₀ : 1 ≤ r) (hr : r ≤ Real.exp U)
      (hH₀ : 0 ≤ H) (hH : 1+H ≤ Real.exp U) (hL₀ : 0 ≤ L) (hL : L ≤ Real.exp U)
      (hρ₀ : 0 ≤ ρpos) (hρ : ρpos ≤ Real.exp U) (hD₀ : 0 ≤ Dpos) (hD : Dpos ≤ Real.exp U)
      (hPeak₀ : 0 ≤ Peak) (hPeak : Peak ≤ Real.exp U) (hBc₀ : 0 ≤ Bc) (hBc : Bc ≤ Real.exp U)
      (hLv₀ : 0 ≤ Lv) (hLv : Lv ≤ Real.exp U) (hJp₀ : 0 ≤ Jprop) (hJp : Jprop ≤ Real.exp U)
      (hFrame₀ : 0 ≤ frameNorm) (hFrame : frameNorm ≤ Real.exp U)
      (hGap : 0 < 1-Kh*(s/Real.pi)^2) (hGapU : (1-Kh*(s/Real.pi)^2)⁻¹ ≤ Real.exp U)
      (hdSound : 0 < dSound) (hdSoundU : dSound⁻¹ ≤ Real.exp U) (hm₀ : m₀ ≠ 0) (hmU : ‖m₀‖⁻¹ ≤ Real.exp U)
      (Bphase Hv Hb Hc Hi Cz : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ)
      (hPhase₀ : ∀ j ≤ q-1, 0 ≤ Bphase j) (hPhase : ∀ j ≤ q-1, Bphase j ≤ Real.exp U)
      (hCo₀ : ∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j)
      (hCo : ∀ j ≤ q, Hv j ≤ Real.exp U ∧ Hb j ≤ Real.exp U ∧ Hc j ≤ Real.exp U ∧ Hi j ≤ Real.exp U)
      (hCz : ∀ j ≤ q, 0 ≤ Cz j ∧ Cz j ≤ Real.exp U)
      (hCaps₀ : ∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j)
      (hCaps : ∀ i ≤ n, ∀ j, Hm i j ≤ Real.exp U ∧ Hu i j ≤ Real.exp U),
      let Q := (N:ℝ)+1
      let θ := (2*Q)⁻¹
      let meanBudget := closedProfileMeanArrayBudget Cs Cd Ce T Plo A r H Bc
        (closedMeanSourceUniformWordCap n (q-1) Peak Bphase Hm Hu) aWt bLin dHigh q
      ∀ {DM AM DK AK rK DP AP rP : ℝ},
      0 ≤ DM → 0 ≤ AM → 0 ≤ DK → 0 ≤ AK → 1 ≤ rK →
      DM = meanBudget.1 → AM = meanBudget.2 →
      let Hm₁ := Function.update Hm n (fun _ => DM)
      let transverseBudget := closedTransverseProfileArrayBudget Cgraph Cmix Cslow Ctransport Cforce T s
        aWt R Δ Jdet dY AM r H L θ ρpos Dpos Δinv Jinv Peak Kh Lv Jprop frameNorm q n Hv Hb Hc Hi Hm₁ Hu
      DK = transverseBudget.1 → AK = transverseBudget.2.1 → rK = transverseBudget.2.2 →
      let CV (i j : ℕ) := Hm₁ i j+Peak*Hu i j
      let Lsrc := closedAcousticInputUniformWordCap n q Cz Hb CV Hm₁ Hu (Hu n) (fun _ => DK)
      let soundBudget := closedLongitudinalStepArrayBudget Csound (max AM AK) (max (2*r) rK) θ H
        dSound (∑ j ∈ range (q+1), Hc j) (∑ j ∈ range (q+1), Hb j) Lsrc Lsrc m₀
      DP = soundBudget.1 → rP = soundBudget.2 → AP = max AM AK+θ*(1+max AM AK) →
      let V := Clog*Q^101*U
      let VA := Cder*Q*UA
      U ≤ V ∧ UA ≤ VA ∧
        DM ≤ Real.exp V ∧ DK ≤ Real.exp V ∧ DP ≤ Real.exp V ∧ rK ≤ Real.exp V ∧ rP ≤ Real.exp V ∧
        1+AM ≤ VA ∧ 1+AK ≤ VA ∧ 1+AP ≤ VA := by
  obtain ⟨Cm₀,Ca,hCm₀,hCa,meanPay⟩ := closedFiniteMeanStepCosts_le_exp Cs Cd Ce aWt bLin dHigh hCs hCd hCe
  obtain ⟨Cp,hCp,longPay⟩ := closedFiniteLongitudinalAfterTransverseCosts_le_exp
  let Cm := max Cm₀ Ca
  let Ct₀ := transverseProfileLogCostConstant Cgraph Cmix Cslow Ctransport Cforce
  let Ct := max 3 Ct₀
  have hCm : 1 ≤ Cm := hCm₀.trans (le_max_left _ _)
  have hCt : 1 ≤ Ct := (by norm_num : (1:ℝ) ≤ 3).trans (le_max_left _ _)
  let Clog := soundProfileStepLogConstant Cm Ct Cp Csound
  let Cder := 2*Ca*Real.exp 1
  have hOne := soundProfileStep_logBudget_chain hCm hCt hCp hSound (U := 1) le_rfl 0 0 0 le_rfl le_rfl
  have hClog : 1 ≤ Clog := by
    have hTrans := hOne.1.trans (hOne.2.1.trans hOne.2.2.1)
    simpa only [Nat.cast_zero,zero_add,one_pow,mul_one] using hTrans
  have hCder : 1 ≤ Cder := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le one_le_two hCa) (Real.one_le_exp zero_le_one)
  refine ⟨Clog,Cder,hClog,hCder,?_⟩
  intro T s Plo R Δ Jdet dY A r H L ρpos Dpos Δinv Jinv Peak Kh Lv Jprop frameNorm dSound Bc U UA m₀ N n q hn hnN hqN
    hU hAU hA₀ hA hPlo hPloU hs hsT hT hWt hWt' hR hΔ₀ hΔ hJ₀ hJ hΔi₀ hΔi hJi₀ hJi hdY₀ hdY hr₀ hr
    hH₀ hH hL₀ hL hρ₀ hρ hD₀ hD hPeak₀ hPeak hBc₀ hBc hLv₀ hLv hJp₀ hJp hFrame₀ hFrame hGap hGapU
    hdSound hdSoundU hm₀ hmU Bphase Hv Hb Hc Hi Cz Hm Hu hPhase₀ hPhase hCo₀ hCo hCz hCaps₀ hCaps Q θ meanBudget
    DM AM DK AK rK DP AP rP hDM₀ hAM₀ hDK₀ hAK₀ hrK₀ hDMeq hAMeq Hm₁ transverseBudget hDKeq hAKeq hrKeq
    CV Lsrc soundBudget hDPeq hrPeq hAPeq V VA
  let Um := 55*Cm*Q^3*U
  let Ut := Ct*Q^82*Um
  let Vm := Ca*UA
  let Vt := Q*(Vm*Real.exp 1)
  -- Both exponent budgets must fit into the logarithmic budget used by
  -- the next numerical comparison. The single polynomial already pays them.
  have hU₁ := hU.trans hAU
  have hQ₁ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hQ₀ := zero_le_one.trans hQ₁
  obtain ⟨hUUm,hUmUt,hUtV,hMeanOrder,hLongOrder,hLongRadius⟩ :=
    soundProfileStep_logBudget_chain hCm hCt hCp hSound hU₁ N n q hnN hqN
  obtain ⟨hDM',hAM'⟩ := meanPay Bphase Hm Hu hn hU hAU hA₀
    ((le_add_of_nonneg_left zero_le_one).trans hA) hPlo hPloU (hs.trans hsT) hT hr₀ hr hH₀
    ((le_add_of_nonneg_left zero_le_one).trans hH) hBc₀ hBc hPeak₀ hPeak hPhase₀ hPhase hCaps₀
    (fun i hi j _ => hCaps i (mem_Icc.mp hi).2 j)
  have hOrd : Cm₀*((q:ℝ)+1)^2*((50+3*((q-1:ℕ):ℝ)+2*(n:ℝ))*U) ≤ Um := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cm₀ Ca) (sq_nonneg _))
      (by positivity [zero_le_one.trans hU₁])).trans hMeanOrder
  have hDMm : DM ≤ Real.exp Um := hDMeq.le.trans (hDM'.trans (Real.exp_le_exp.mpr hOrd))
  have hAMm : 1+AM ≤ Vm := by rw [hAMeq]; exact hAM'
  -- The smaller exponent budget can be smaller than its logarithmic
  -- counterpart by using the same coarse constant at the next passage.
  have hCam : Ca ≤ 55*Cm := (le_max_right Cm₀ Ca).trans
    (le_mul_of_one_le_left (zero_le_one.trans hCm) (by norm_num))
  have hVmUm : Vm ≤ Um := by
    calc
      _ ≤ (55*Cm)*U := mul_le_mul hCam hAU (zero_le_one.trans hU) (by positivity [zero_le_one.trans hCm])
      _ ≤ Um := by
        rw [show Um = (55*Cm)*(Q^3*U) by dsimp only [Um]; ring]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (zero_le_one.trans hU₁) (one_le_pow₀ hQ₁)) (by positivity [zero_le_one.trans hCm])
  have hUpm {x : ℝ} (hx : x ≤ Real.exp U) : x ≤ Real.exp Um := hx.trans (Real.exp_le_exp.mpr hUUm)
  have hUpt {x : ℝ} (hx : x ≤ Real.exp U) : x ≤ Real.exp Ut := hx.trans (Real.exp_le_exp.mpr (hUUm.trans hUmUt))
  have hMcost₀ (i j : ℕ) : 0 ≤ Hm₁ i j ∧ 0 ≤ Hu i j := by
    refine ⟨?_,(hCaps₀ i j).2⟩
    by_cases hi : i=n
    · subst i; simpa only [Hm₁,Function.update_self] using hDM₀
    · simpa only [Hm₁,Function.update_of_ne hi] using (hCaps₀ i j).1
  have hMcost (i : ℕ) (hi : i ∈ Icc 1 n) (j : ℕ) (_ : j ≤ q-1) : Hm₁ i j ≤ Real.exp Um ∧ Hu i j ≤ Real.exp Um := by
    refine ⟨?_,hUpm (hCaps i (mem_Icc.mp hi).2 j).2⟩
    by_cases he : i=n
    · subst i; simpa only [Hm₁,Function.update_self] using hDMm
    · simpa only [Hm₁,Function.update_of_ne he] using hUpm (hCaps i (mem_Icc.mp hi).2 j).1
  obtain ⟨hDK',hAK',hrK'⟩ := closedTransverseProfileArrayBudget_le_exp
    (a := AM) (UA := Vm) (U := Um) N q n hqN hn hnN (hU₁.trans hUUm) hAM₀ hAMm hVmUm
    hGraph hMix hSlow hTransport hForce hs hsT (hUpm hT) hWt hWt' hR hΔ₀ (hUpm hΔ) hJ₀ (hUpm hJ)
    hΔi₀ (hUpm hΔi) hJi₀ (hUpm hJi) hdY₀ (hUpm hdY) hr₀ (hUpm hr) hH₀ (hUpm ((le_add_of_nonneg_left zero_le_one).trans hH))
    hL₀ (hUpm hL) hρ₀ (hUpm hρ) hD₀ (hUpm hD) hPeak₀ (hUpm hPeak) hLv₀ (hUpm hLv) hJp₀ (hUpm hJp)
    hFrame₀ (hUpm hFrame) hGap (hUpm hGapU) Hv Hb Hc Hi Hm₁ Hu hCo₀
    (fun j hj => let h := hCo j (hj.trans (Nat.sub_le _ _)); ⟨hUpm h.1,hUpm h.2.1,hUpm h.2.2.1,hUpm h.2.2.2⟩)
    hMcost₀ hMcost
  obtain ⟨hTransOrder,hTransRadius⟩ := transverseProfileArrayLogCosts_le_common
    hGraph hMix hSlow hTransport hForce ((zero_le_one.trans hU₁).trans hUUm) hQ₁
  have hLiftTrans : Ct₀*Q^82*Um ≤ Ut := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 3 Ct₀) (pow_nonneg hQ₀ _)) ((zero_le_one.trans hU₁).trans hUUm)
  have hDKt : DK ≤ Real.exp Ut := hDKeq.le.trans (hDK'.trans (Real.exp_le_exp.mpr (hTransOrder.trans hLiftTrans)))
  have hrKt : rK ≤ Real.exp Ut := hrKeq.le.trans (hrK'.trans (Real.exp_le_exp.mpr (hTransRadius.trans hLiftTrans)))
  have hVm₀ : 0 ≤ Vm := mul_nonneg (zero_le_one.trans hCa) (zero_le_one.trans hU)
  have hAKt : 1+AK ≤ Vt := by
    rw [hAKeq]
    exact hAK'.trans (mul_le_mul_of_nonneg_right (add_le_add (show (q:ℝ) ≤ N by exact_mod_cast hqN) le_rfl)
      (mul_nonneg hVm₀ (Real.exp_nonneg _)))
  have hVmVt : Vm ≤ Vt := (le_mul_of_one_le_right hVm₀ (Real.one_le_exp zero_le_one)).trans
    (le_mul_of_one_le_left (mul_nonneg hVm₀ (Real.exp_nonneg _)) hQ₁)
  have hVtUt : Vt ≤ Ut := by
    have hExp : Real.exp 1 ≤ Ct := (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 3)).trans
      (le_max_left _ _)
    have hQ82 : Q ≤ Q^82 := by simpa only [pow_one] using pow_le_pow_right₀ hQ₁ (by decide : 1 ≤ 82)
    calc
      Vt = (Real.exp 1*Q)*Vm := by dsimp only [Vt]; ring
      _ ≤ Ut := mul_le_mul (mul_le_mul hExp hQ82 hQ₀ (zero_le_one.trans hCt)) hVmUm hVm₀
        (mul_nonneg (zero_le_one.trans hCt) (pow_nonneg hQ₀ _))
  obtain ⟨hDP',hrP',hAP'⟩ := longPay N n q Cz Hb Hc Hm Hu
    (hU₁.trans (hUUm.trans hUmUt)) hSound hAM₀ hAK₀ (hAMm.trans hVmVt) hAKt hVtUt hH₀ hdSound hm₀
    hr₀ hrK₀ (hUpt hr) hrKt (hUpt hH) (hUpt hdSoundU) (hUpt hmU)
    hDM₀ (hDMm.trans (Real.exp_le_exp.mpr hUmUt)) hDK₀ hDKt hPeak₀ (hUpt hPeak)
    (fun j hj => let h := hCo₀ j; let h' := hCo j hj; let hz := hCz j hj;
      ⟨⟨hz.1,hUpt hz.2⟩,⟨h.2.1,hUpt h'.2.1⟩,⟨h.2.2.1,hUpt h'.2.2.1⟩⟩)
    (fun i hi j _ => let h := hCaps₀ i j; let h' := hCaps i hi j;
      ⟨⟨h.1,hUpt h'.1⟩,⟨h.2,hUpt h'.2⟩⟩)
  have hDP := hDPeq.le.trans (hDP'.trans (Real.exp_le_exp.mpr hLongOrder))
  have hrP' := hrPeq.le.trans (hrP'.trans (Real.exp_le_exp.mpr hLongRadius))
  have hVA : VA = 2*Q*(Vm*Real.exp 1) := by dsimp only [VA,Cder,Vm]; ring
  have hAP : 1+AP ≤ 2*Q*(Vm*Real.exp 1) := by
    rw [hAPeq]
    exact hAP'.trans_eq (by dsimp only [Vt]; ring)
  obtain ⟨hUAV,hAMV,hAKV,hAPV⟩ := soundProfileStep_derivativeBudget_chain (Atrans := AK) N q hqN hU hCa hAMm
    (by rw [hAKeq]; exact hAK') hAP
  rw [hVA]
  exact ⟨hUUm.trans (hUmUt.trans hUtV),hUAV,hDMm.trans (Real.exp_le_exp.mpr (hUmUt.trans hUtV)),
    hDKt.trans (Real.exp_le_exp.mpr hUtV),hDP,hrKt.trans (Real.exp_le_exp.mpr hUtV),hrP',hAMV,hAKV,hAPV⟩

end ChaplyginBlowup.Acoustic
