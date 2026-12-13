import ChaplyginBlowup.PreparedPacketCommonGeometryHistoryGate
import ChaplyginBlowup.PreparedPacketSolverScalePayment

/-! One frequency threshold pays the measured geometry, old-window costs,
and the fixed inverse parameters of the actual Newton solver. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped NNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight
open Sobolev (angularFourierFactor)

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 24000000 in
theorem exists_preparedPacket_jointFrequencyGate
    {Cmajor : ℝ} (hCmajor : 1 ≤ Cmajor) (b N degree q : ℕ)
    {E Λ : ℝ} (hE : 0 ≤ E) (hΛ : 0 ≤ Λ)
    (C₀ LradData Λrad LvelData Lhist : ℝ) :
    let Lf := soundFibreEquiv.symm.toContinuousLinearMap
    let Cstate := 20+5*(N:ℝ)+‖Lf‖
    let Crad := 6+(3:ℝ)^16+Real.log (3+15*(‖Lf‖*N*(1+8*N))+72*C₀*N)
    let Lrad := 1+Crad*LradData+Λrad
    let Lvel := (Cstate+7)*LvelData
    let Mh := (2:ℝ)^(q+1)*(2:ℝ)^q
    let Wh := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
    ∃ Lpacket : ℝ, 1 ≤ Lpacket ∧
    ∀ {T a R Peak Ξ ΞA freq d e η Jcap remainder P₀ cost ε ν : ℝ}
      {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
      {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading),
      let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
      let U := M*Ξ
      let UA := M*ΞA
      1 ≤ ΞA → ΞA ≤ Ξ → 0 < freq → Lpacket*Ξ ≤ Real.log freq →
      0 ≤ Peak → Peak ≤ Real.exp U → P.CommonCostBound U UA →
      0 < e → 0 < η → Real.log η⁻¹ ≤ Λ*Ξ → cost ≤ Lhist*Ξ →
      ∀ (C B Hparent Hψ : ℕ → ℝ) (l : Space →L[ℝ] ℝ) (J J₂ : ℝ≥0),
      (∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ (0 ≤ B j ∧ B j ≤ Real.exp U)) →
      (∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U) →
      (∀ j ≤ 2, 0 ≤ Hψ j ∧ Hψ j ≤ Real.exp U) →
      (T ≤ Real.exp U ∧ ‖l‖ ≤ Real.exp U ∧ (J:ℝ) ≤ Real.exp U ∧ (J₂:ℝ) ≤ Real.exp U) →
      (d⁻¹ ≤ Real.exp (E*Ξ) ∧ e⁻¹ ≤ Real.exp (E*Ξ) ∧ Jcap ≤ Real.exp (E*Ξ) ∧
        remainder ≤ Real.exp (E*Ξ) ∧ P₀^276 ≤ Real.exp (E*Ξ)) →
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
      let Ls := (snd ℝ Space ℝ).comp Lf
      let Lv := (fst ℝ Space ℝ).comp Lf
      let Cmass := ‖Ls‖*(HC*weight 1 P.A P.r)
      let Cmom := ‖Lv‖*(4*(HC*weight 2 P.A P.r))
      let Bword := 1+∑ i ∈ Icc 1 N, ∑ j ∈ range 4, wt i j
      let Bflow := ‖Lf‖*Bword*weight 1 P.A P.r
      4 ≤ freq ∧ L ≤ freq ∧ Ader ≤ 1+Real.log freq ∧ (N:ℝ)*Bflow*freq⁻¹ ≤ e ∧
      Lrad*Ξ ≤ Real.log freq ∧ Lvel*Ξ ≤ Real.log freq ∧
      cost ≤ (1/4:ℝ)*Real.log freq ∧ Mh*Wh/angularFourierFactor ≤ freq ∧
      (∀ {α : ℝ}, Real.log α+((q:ℝ)+2)*Real.log freq ≤ -(Lhist*Ξ) →
        cost+Real.log α+(q:ℝ)*Real.log freq ≤ -2*Real.log freq) ∧
      ∃ Y W : ℝ, 1 ≤ Y ∧ Y^4 = freq ∧ 12/freq ≤ η ∧ 8/Y ≤ η ∧
        T ≤ Y ∧ d⁻¹ ≤ Y ∧ e⁻¹ ≤ Y ∧ Jcap ≤ Y ∧ remainder ≤ Y ∧ P₀^276 ≤ Y ∧
        Dφ ≤ Y ∧ Cmass ≤ Y ∧ Cmom ≤ Y ∧
        1 ≤ W ∧ T ≤ Real.exp W ∧ ‖l‖ ≤ Real.exp W ∧ (J:ℝ) ≤ Real.exp W ∧
        ((J^2*J₂:ℝ≥0):ℝ) ≤ Real.exp W ∧ (Real.toNNReal (5*Bflow):ℝ) ≤ Real.exp W ∧
        2+((Finset.Icc 3 N).card:ℝ) ≤ Real.exp W ∧ 11*W ≤ Real.log freq ∧
      let Ysolver := Real.exp ((7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)+5)*(1+Real.log freq))
      P₀^276 ≤ Ysolver ∧ T⁻¹ ≤ Ysolver ∧ ε⁻¹ ≤ Ysolver ∧
        (1-ν)⁻¹ ≤ Ysolver ∧ 1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Ysolver := by
  intro Lf Cstate Crad Lrad Lvel Mh Wh
  have fullGate := @exists_preparedPacket_commonGeometryHistoryGate Cmajor hCmajor b N degree q
    E Λ hE hΛ C₀ LradData Λrad LvelData Lhist
  obtain ⟨L₀,hL₀,openGate⟩ := fullGate
  let L := max L₀ E
  refine ⟨L,hL₀.trans (le_max_left _ _),?_⟩
  intro T a R Peak Ξ ΞA freq d e η Jcap remainder P₀ cost ε ν X normal K old φ amp leading P M U UA
    hΞA hAΞ hf hGate hPeak hPeakU hCommon he hη hηInv hHist C B Hparent Hψ l J J₂ hCB hParent hTime hFlow
    hOuter hFixed cov Dφ Ctime wt Sc Rc HC Lgraph A₀ Ader Ls Lv Cmass Cmom Bword Bflow
  have hx : 0 ≤ Ξ := zero_le_one.trans (hΞA.trans hAΞ)
  have hCommonLog : L₀*Ξ ≤ Real.log freq := (mul_le_mul_of_nonneg_right (le_max_left L₀ E) hx).trans hGate
  have hSolverLog : E*Ξ ≤ Real.log freq := (mul_le_mul_of_nonneg_right (le_max_right L₀ E) hx).trans hGate
  have ready := @openGate T a R Peak Ξ ΞA freq d e η Jcap remainder P₀ cost X normal K old φ amp leading P
    hΞA hAΞ hf hCommonLog hPeak hPeakU hCommon he hη hηInv hHist C B Hparent Hψ l J J₂ hCB hParent hTime
    hFlow hOuter
  obtain ⟨hFour,hGraph,hDer,hDist,hRad,hVel,hHistPay,hHistFixed,hAmp,hOuterReady⟩ := ready
  obtain ⟨Y,W,hY,hScale,hMassErr,hTailErr,hT,hD,he',hJ,hRem,hP₀,hφ,hMass,hMom,hW,hTW,hl,hJl,hJ₂,hWcost,hWsum,hWpay⟩ :=
    hOuterReady
  have hf₁ : (1:ℝ) ≤ freq := (by norm_num : (1:ℝ) ≤ 4).trans hFour
  have hBudget := @preparedPacket_solverScale_pays_parameterCaps freq Ξ E T ε ν a P₀ Y
    hf₁ hY hScale hSolverLog hP₀ hFixed
  exact ⟨hFour,hGraph,hDer,hDist,hRad,hVel,hHistPay,hHistFixed,hAmp,Y,W,hY,hScale,hMassErr,hTailErr,hT,hD,he',
    hJ,hRem,hP₀,hφ,hMass,hMom,hW,hTW,hl,hJl,hJ₂,hWcost,hWsum,hWpay,hBudget⟩

end ChaplyginBlowup.Acoustic
