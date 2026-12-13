import ChaplyginBlowup.PreparedPacketGraphGatesFromFiniteMajorant
import ChaplyginBlowup.PreparedPacketQuarterFrequencyGate
import ChaplyginBlowup.PreparedPacketLiftedFlowGateFromPrefix
import ChaplyginBlowup.SoundProfileClosedStateCost

/-! One logarithmic threshold for the actual state, residual and lifted-flow
coefficients of a completed finite prefix. -/

noncomputable section
open Set Finset ContinuousLinearMap InnerProductSpace
open scoped NNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option synthInstance.maxHeartbeats 800000 in
set_option maxRecDepth 9500 in
set_option maxHeartbeats 16000000 in
theorem exists_preparedPacket_commonMeasuredFrequencyGate
    {Cmajor : ℝ} (hCmajor : 1 ≤ Cmajor) (b N degree : ℕ)
    {E Λ : ℝ} (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) :
    ∃ Lfrequency : ℝ, 1 ≤ Lfrequency ∧
    ∀ {T a R Peak Ξ ΞA freq d e η Jcap remainder P₀ : ℝ}
      {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
      {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading),
      let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
      let U := M*Ξ
      let UA := M*ΞA
      1 ≤ ΞA → ΞA ≤ Ξ → 0 < freq → Lfrequency*Ξ ≤ Real.log freq →
      0 ≤ Peak → Peak ≤ Real.exp U → P.CommonCostBound U UA →
      0 < e → 0 < η → Real.log η⁻¹ ≤ Λ*Ξ →
      ∀ (C B Hparent Hψ : ℕ → ℝ) (l : Space →L[ℝ] ℝ) (J J₂ : ℝ≥0),
      (∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ (0 ≤ B j ∧ B j ≤ Real.exp U)) →
      (∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U) →
      (∀ j ≤ 2, 0 ≤ Hψ j ∧ Hψ j ≤ Real.exp U) →
      (T ≤ Real.exp U ∧ ‖l‖ ≤ Real.exp U ∧ (J:ℝ) ≤ Real.exp U ∧ (J₂:ℝ) ≤ Real.exp U) →
      (d⁻¹ ≤ Real.exp (E*Ξ) ∧ e⁻¹ ≤ Real.exp (E*Ξ) ∧ Jcap ≤ Real.exp (E*Ξ) ∧
        remainder ≤ Real.exp (E*Ξ) ∧ P₀^276 ≤ Real.exp (E*Ξ)) →
      let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
      let Dφ := 1+‖toCov‖*B 0
      let Ctime := ∑ j ∈ range 3, Hψ j
      let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
      let Sc (j : ℕ) := Hparent j+∑ i ∈ Icc 1 N, wt i j
      let Rc (j : ℕ) := ∑ k ∈ Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt
      let HC := (∑ j ∈ range 4, Sc j)+(∑ j ∈ range 3, |Rc j|)
      let L := preparedPacketPhaseGraphOrderCap P.A (2*P.r) Ctime HC P.r Dφ b
      let A₀ := max P.A 33
      let Ader := (2:ℝ)^15*((2:ℝ)^15*(A₀+(1+A₀)))
      let Ls := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
      let Lv := (fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
      let Cmass := ‖Ls‖*(HC*weight 1 P.A P.r)
      let Cmom := ‖Lv‖*(4*(HC*weight 2 P.A P.r))
      let Bword := 1+∑ i ∈ Icc 1 N, ∑ j ∈ range 4, wt i j
      let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
      2 ≤ freq ∧ L ≤ freq ∧ Ader ≤ 1+Real.log freq ∧ (N:ℝ)*Bflow*freq⁻¹ ≤ e ∧
      ∃ Y W : ℝ, 1 ≤ Y ∧ Y^4 = freq ∧ 12/freq ≤ η ∧ 8/Y ≤ η ∧
        T ≤ Y ∧ d⁻¹ ≤ Y ∧ e⁻¹ ≤ Y ∧ Jcap ≤ Y ∧ remainder ≤ Y ∧ P₀^276 ≤ Y ∧
        Dφ ≤ Y ∧ Cmass ≤ Y ∧ Cmom ≤ Y ∧
        1 ≤ W ∧ T ≤ Real.exp W ∧ ‖l‖ ≤ Real.exp W ∧ (J:ℝ) ≤ Real.exp W ∧
        ((J^2*J₂:ℝ≥0):ℝ) ≤ Real.exp W ∧ (Real.toNNReal (5*Bflow):ℝ) ≤ Real.exp W ∧
        2+((Finset.Icc 3 N).card:ℝ) ≤ Real.exp W ∧ 11*W ≤ Real.log freq := by
  obtain ⟨Lgraph,hLgraph,graph⟩ := exists_preparedPacket_graphGates_of_finiteMajorant hCmajor b N degree
  let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
  let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let Lf := soundFibreEquiv.symm.toContinuousLinearMap
  let Ls := (snd ℝ Space ℝ).comp Lf
  let Lv := (fst ℝ Space ℝ).comp Lf
  let ks := 20+5*(N:ℝ)+‖Lf‖
  let kr := 67000+3*((N:ℝ)+1)+‖Ls‖+‖Lv‖
  let kp := 2+‖toCov‖
  let kf := max ((N:ℝ)+3) (16+8*(N:ℝ)+5*‖Lf‖)
  let Q := max E (max M (max (kp*M) (max (ks*M) (kr*M))))
  let Lquarter := 4*(1+Q+Λ+Real.log 12)
  let Lflow := 11*(kf*M)
  let Lfrequency := max (max Lgraph (Real.log 2)) (max Lquarter Lflow)
  have hM : 1 ≤ M := one_le_finiteSoundProfileLevelMajorant hCmajor N degree (N-2)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hQL : M ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hQ₀ : 0 ≤ Q := hE.trans (le_max_left _ _)
  have hGraphL : Lgraph ≤ Lfrequency := (le_max_left _ _).trans (le_max_left _ _)
  have hLog2L : Real.log 2 ≤ Lfrequency := (le_max_right _ _).trans (le_max_left _ _)
  have hQuarterL : Lquarter ≤ Lfrequency := (le_max_left _ _).trans (le_max_right _ _)
  have hFlowL : Lflow ≤ Lfrequency := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Lfrequency,hLgraph.trans hGraphL,?_⟩
  intro T a R Peak Ξ ΞA freq d e η Jcap remainder P₀ X normal K old φ amp leading P major U UA
    hΞA hAΞ hFreq hGate hPeak hPeakU hCost he hη hInv C B Hparent Hψ l J J₂ hCB hParent hψ hParentFlow hOutside
    cov Dφ Ctime wt Sc Rc HC L A₀ Ader Ls' Lv' Cmass Cmom Bword Bflow
  have hΞ : 1 ≤ Ξ := hΞA.trans hAΞ
  have hΞ₀ : 0 ≤ Ξ := zero_le_one.trans hΞ
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hM hΞ
  have hUA : 1 ≤ UA := one_le_mul_of_one_le_of_one_le hM hΞA
  have hAU : UA ≤ U := mul_le_mul_of_nonneg_left hAΞ hM₀
  have pays (k : ℝ) (hk : k ≤ Lfrequency) : k*Ξ ≤ Real.log freq :=
    (mul_le_mul_of_nonneg_right hk hΞ₀).trans hGate
  have hf₂ : 2 ≤ freq := by
    rw [← Real.exp_log (show 0 < (2:ℝ) by norm_num),← Real.exp_log hFreq]
    exact Real.exp_le_exp.mpr ((le_mul_of_one_le_right (Real.log_nonneg one_le_two) hΞ).trans
      (pays _ hLog2L))
  have hf : 1 ≤ freq := one_le_two.trans hf₂
  obtain ⟨hGraph,hAder⟩ := @graph T a R Peak Ξ ΞA freq X normal K old φ amp leading P
    hΞA hAΞ hf (pays _ hGraphL) hPeak hPeakU hCost C B Hparent Hψ hCB hParent hψ
  obtain ⟨Y,hY,hScale,hMassGate,hTailGate,hYpay⟩ :=
    exists_preparedPacket_quarterFrequency_of_logGate hf hΞ hQ₀ hΛ hη hInv (pays _ hQuarterL)
  have qPay (k : ℝ) (hk : k ≤ Q) : Real.exp (k*Ξ) ≤ Y :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hΞ₀)).trans hYpay
  have hkState : ks*M ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hkResidual : kr*M ≤ Q :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hkPhase : kp*M ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hOutsidePay : Real.exp (E*Ξ) ≤ Y := qPay E (le_max_left _ _)
  have hTpay : T ≤ Y := hParentFlow.1.trans (qPay M hQL)
  obtain ⟨_,_,hStateCost,_,_⟩ := @ClosedSoundProfilePrefix.stateCaps_le_exp_of_commonCost
    T a R Peak U UA N X normal K old φ amp leading P hU hPeak hPeakU hCost hAU
  have hStatePay : (N:ℝ)*Bflow ≤ Y := hStateCost.trans (by
    simpa only [U,major,M,mul_assoc] using qPay (ks*M) hkState)
  have hEpay := hOutside.2.1.trans hOutsidePay
  have hClose := preparedPacket_stateDistance_le_of_quarter_frequency hY hScale he hStatePay hEpay
  obtain ⟨_,_,hMassCost,hMomCost,_⟩ := @ClosedSoundProfilePrefix.newtonResidualCaps_le_exp_of_commonCost
    T a R Peak U UA N X normal K old φ amp leading P hU hPeak hPeakU hCost hAU C B Hparent hCB hParent
  have hResPay : Real.exp (kr*U) ≤ Y := by
    simpa only [U,major,M,mul_assoc] using qPay (kr*M) hkResidual
  have hPhasePay : Dφ ≤ Y := by
    have hCov : 0 ≤ ‖toCov‖ := norm_nonneg toCov
    have hExp : 1 ≤ Real.exp U := Real.one_le_exp (zero_le_one.trans hU)
    have hCoefficient : 1+‖toCov‖ ≤ Real.exp ((1+‖toCov‖)*U) :=
      (le_mul_of_one_le_right (by positivity) hU).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      _ ≤ (1+‖toCov‖)*Real.exp U := (add_le_add hExp
        (mul_le_mul_of_nonneg_left (hCB 0 (by decide)).2.2 hCov)).trans_eq (by ring)
      _ ≤ Real.exp ((1+‖toCov‖)*U)*Real.exp U :=
        mul_le_mul_of_nonneg_right hCoefficient (Real.exp_nonneg _)
      _ = Real.exp (kp*U) := by rw [← Real.exp_add]; congr 1; dsimp only [kp]; ring
      _ ≤ Y := by simpa only [U,major,M,mul_assoc] using qPay (kp*M) hkPhase
  have hFlowPay : 11*(kf*U) ≤ Real.log freq := by
    simpa only [U,major,M,Lflow,mul_assoc] using pays Lflow hFlowL
  obtain ⟨W,_,hW,hTW,hlW,hJW,hJ₂W,hFlowW,hTailW,hGateW⟩ :=
    @ClosedSoundProfilePrefix.liftedFlowGate_of_commonCost T a R Peak U UA freq N X normal K old φ amp leading
      P hUA hAU hPeak hPeakU hCost l J J₂ hParentFlow.1 hParentFlow.2.1 hParentFlow.2.2.1
      hParentFlow.2.2.2 hFlowPay
  exact ⟨hf₂,hGraph,hAder,hClose,Y,W,hY,hScale,hMassGate,hTailGate,hTpay,hOutside.1.trans hOutsidePay,
    hEpay,hOutside.2.2.1.trans hOutsidePay,hOutside.2.2.2.1.trans hOutsidePay,
    hOutside.2.2.2.2.trans hOutsidePay,hPhasePay,hMassCost.trans hResPay,hMomCost.trans hResPay,
    hW,hTW,hlW,hJW,hJ₂W,hFlowW,hTailW,hGateW⟩

end ChaplyginBlowup.Acoustic
