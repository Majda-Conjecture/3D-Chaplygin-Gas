import ChaplyginBlowup.PreparedPacketJointFrequencyGate

/-! The single pre-frequency bound pays the actual margins together with
the lifted flow, history, and common-radius solver on the same finite sum. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped NNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight
open Sobolev (angularFourierFactor)

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 35000000 in
/-- A single pre-frequency coefficient for the complete child's graph,
the physical margins, and the history costs. -/
theorem exists_preparedPacket_completeChildFrequencyGate
    {Cmajor : ℝ} (hCmajor : 1 ≤ Cmajor) (b N degree q : ℕ)
    {E Λ Λrad : ℝ} (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) (C₀ Lhist : ℝ) :
    let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
    let Lf := soundFibreEquiv.symm.toContinuousLinearMap
    let Cstate := 20+5*(N:ℝ)+‖Lf‖
    let Ccost := 67000+3*((N:ℝ)+1)+‖(snd ℝ Space ℝ).comp Lf‖+‖(fst ℝ Space ℝ).comp Lf‖
    let Ccurv := 17*(20+(2:ℝ)^16+16*‖(snd ℝ Space ℝ).comp Lf‖*(1+8*N)+4*Real.pi+N)
    let Crad := 6+(3:ℝ)^16+Real.log (3+15*(‖Lf‖*N*(1+8*N))+72*C₀*N)
    let Lmargins := max (max (4*Cstate) (max (4*Ccurv) (4*Ccost))*M)
      (max ((Cstate+7)*M) (1+Crad*((Ccost+1)*M)+Λrad))
    let Mh := (2:ℝ)^(q+1)*(2:ℝ)^q
    let Wh := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
    ∃ Lpacket : ℝ, 1 ≤ Lpacket ∧
    ∀ {T a R Peak Ξ ΞA freq d e η P₀ cost ε ν Jold Pfast : ℝ}
      {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
      {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading),
      let U := M*Ξ
      let UA := M*ΞA
      1 ≤ ΞA → ΞA ≤ Ξ → 0 < freq → Lpacket*Ξ ≤ Real.log freq →
      0 ≤ Peak → Peak ≤ Real.exp U → P.CommonCostBound U UA →
      0 < e → 0 < η → Real.log η⁻¹ ≤ Λ*Ξ → cost ≤ Lhist*Ξ →
      0 ≤ Jold → 0 ≤ Pfast → Jold+Pfast+2 ≤ P₀ →
      ∀ (C B Hparent Hψ : ℕ → ℝ) (l : Space →L[ℝ] ℝ) (J J₂ : ℝ≥0),
      (∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ (0 ≤ B j ∧ B j ≤ Real.exp U)) →
      (∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U) →
      (∀ j ≤ 2, 0 ≤ Hψ j ∧ Hψ j ≤ Real.exp U) →
      (T ≤ Real.exp U ∧ ‖l‖ ≤ Real.exp U ∧ (J:ℝ) ≤ Real.exp U ∧ (J₂:ℝ) ≤ Real.exp U) →
      (d⁻¹ ≤ Real.exp (E*Ξ) ∧ e⁻¹ ≤ Real.exp (E*Ξ) ∧ P₀^276 ≤ Real.exp (E*Ξ)) →
      (T⁻¹ ≤ Real.exp (E*Ξ) ∧ ε⁻¹ ≤ Real.exp (E*Ξ) ∧ (1-ν)⁻¹ ≤ Real.exp (E*Ξ) ∧
        1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Real.exp (E*Ξ)) →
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
      let Bword := 1+∑ i ∈ Icc 1 N, ∑ j ∈ range 4, wt i j
      let Bflow := ‖Lf‖*Bword*weight 1 P.A P.r
      let quarter := Real.exp (Real.log freq/4)
      let Ysolver := Real.exp ((7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)+5)*(1+Real.log freq))
      4 ≤ freq ∧ L ≤ freq ∧ Ader ≤ 1+Real.log freq ∧ (N:ℝ)*Bflow*freq⁻¹ ≤ e ∧
      Lmargins*Ξ ≤ Real.log freq ∧ cost ≤ (1/4:ℝ)*Real.log freq ∧ Mh*Wh/angularFourierFactor ≤ freq ∧
      (∀ {α : ℝ}, Real.log α+((q:ℝ)+2)*Real.log freq ≤ -(Lhist*Ξ) →
        cost+Real.log α+(q:ℝ)*Real.log freq ≤ -2*Real.log freq) ∧
      (e⁻¹ ≤ quarter ∧ quarter ≤ Ysolver ∧ P₀^276 ≤ quarter ∧ T ≤ quarter ∧ d⁻¹ ≤ quarter ∧ Dφ ≤ quarter) ∧
      (12/freq ≤ η ∧ 8/quarter ≤ η) ∧
      (P₀^276 ≤ Ysolver ∧ T⁻¹ ≤ Ysolver ∧ ε⁻¹ ≤ Ysolver ∧
        (1-ν)⁻¹ ≤ Ysolver ∧ 1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Ysolver) ∧
      ∃ W : ℝ, 1 ≤ W ∧ T ≤ Real.exp W ∧ ‖l‖ ≤ Real.exp W ∧ (J:ℝ) ≤ Real.exp W ∧
        ((J^2*J₂:ℝ≥0):ℝ) ≤ Real.exp W ∧ (Real.toNNReal (5*Bflow):ℝ) ≤ Real.exp W ∧
        2+((Finset.Icc 3 N).card:ℝ) ≤ Real.exp W ∧ 11*W ≤ Real.log freq := by
  intro M Lf Cstate Ccost Ccurv Crad Lmargins Mh Wh
  let E₁ := max E (Ccurv*M)
  have hE₁ : 0 ≤ E₁ := hE.trans (le_max_left _ _)
  obtain ⟨L₀,hL₀,gate⟩ := exists_preparedPacket_jointFrequencyGate hCmajor b N degree q
    hE₁ hΛ C₀ ((Ccost+1)*M) Λrad M Lhist
  let Lpacket := max L₀ Lmargins
  refine ⟨Lpacket,hL₀.trans (le_max_left _ _),?_⟩
  intro T a R Peak Ξ ΞA freq d e η P₀ cost ε ν Jold Pfast X normal K old φ amp leading P U UA
    hΞA hAΞ hf hLog hPeak hPeakU hCommon he hη hηInv hHist hJold hFast hJreserve C B Hparent Hψ l J J₂
    hCB hParent hTime hFlow hOutside hFixed
    cov Dφ Ctime wt Sc Rc HC L A₀ Ader Bword Bflow quarter Ysolver
  have hΞ : 0 ≤ Ξ := zero_le_one.trans (hΞA.trans hAΞ)
  have gatePay : L₀*Ξ ≤ Real.log freq := (mul_le_mul_of_nonneg_right (le_max_left _ _) hΞ).trans hLog
  have marginPay : Lmargins*Ξ ≤ Real.log freq := (mul_le_mul_of_nonneg_right (le_max_right _ _) hΞ).trans hLog
  have hExp : Real.exp (E*Ξ) ≤ Real.exp (E₁*Ξ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hΞ)
  let Jcap := Jold+Pfast+1
  let remainder := Real.exp (Ccurv*U)
  have hJcap₀ : 0 ≤ Jcap := by dsimp only [Jcap]; positivity
  have hJsmall : Jcap+1 ≤ P₀ := by dsimp [Jcap]; linarith only [hJreserve]
  have hP₀ : 1 ≤ P₀ := (le_add_of_nonneg_left hJcap₀).trans hJsmall
  have hJpower : Jcap ≤ P₀^276 :=
    ((le_add_of_nonneg_right zero_le_one).trans hJsmall).trans (le_self_pow₀ hP₀ (by decide))
  have hRemainder : remainder ≤ Real.exp (E₁*Ξ) := by
    apply Real.exp_le_exp.mpr
    change Ccurv*(M*Ξ) ≤ E₁*Ξ
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hΞ
  obtain ⟨hFour,hGraph,hDer,hDist,_,_,hHistPay,hHistFixed,hAmp,Y,W,hY,hScale,hMassGate,hTailGate,hT,
    hd,hePay,_,_,hPquarter,hPhase,_,_,hW,hTW,hl,hJl,hJ₂,hWcost,hWsum,hWpay,hBudget⟩ :=
    @gate T a R Peak Ξ ΞA freq d e η Jcap remainder P₀ cost ε ν X normal K old φ amp leading P
      hΞA hAΞ hf gatePay hPeak hPeakU hCommon he hη hηInv hHist C B Hparent Hψ l J J₂ hCB hParent hTime hFlow
      ⟨hOutside.1.trans hExp,hOutside.2.1.trans hExp,(hJpower.trans hOutside.2.2).trans hExp,
        hRemainder,hOutside.2.2.trans hExp⟩
      ⟨hFixed.1.trans hExp,hFixed.2.1.trans hExp,hFixed.2.2.1.trans hExp,hFixed.2.2.2.trans hExp⟩
  have hQuarter : Y = quarter := by
    have hY₀ := zero_lt_one.trans_le hY
    calc
      Y = Real.exp (Real.log Y) := (Real.exp_log hY₀).symm
      _ = quarter := by
        dsimp only [quarter]
        rw [← hScale,Real.log_pow]
        congr 1
        ring
  have hYfreq : Y ≤ freq := by
    rw [← hScale]
    exact le_self_pow₀ hY (by decide)
  have hBtrial : 1 ≤ 7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)+5 := by
    linarith only [Real.log_nonneg (le_max_left (1:ℝ) preparedPacketClosedGraphDerivativeConstant)]
  have hG : 1 ≤ 1+Real.log freq := le_add_of_nonneg_right (Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 4).trans hFour))
  have hFreqY : freq ≤ Ysolver := calc
    _ = Real.exp (Real.log freq) := (Real.exp_log hf).symm
    _ ≤ Real.exp (1+Real.log freq) := Real.exp_le_exp.mpr (le_add_of_nonneg_left zero_le_one)
    _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_left (zero_le_one.trans hG) hBtrial)
  rw [hQuarter] at hT hd hePay hPquarter hPhase hTailGate
  exact ⟨hFour,hGraph,hDer,hDist,marginPay,hHistPay,hHistFixed,hAmp,
    ⟨hePay,hQuarter ▸ (hYfreq.trans hFreqY),hPquarter,hT,hd,hPhase⟩,
    ⟨hMassGate,hTailGate⟩,hBudget,W,hW,hTW,hl,hJl,hJ₂,hWcost,hWsum,hWpay⟩

end ChaplyginBlowup.Acoustic
