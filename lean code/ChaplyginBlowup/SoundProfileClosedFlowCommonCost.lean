import ChaplyginBlowup.SoundProfileClosedStateCost
import ChaplyginBlowup.SoundProfileClosedPacketFlow

/-! Pay the lifted flow of one actual completed prefix using its common
cost, while keeping the final physical exponent independent of its length. -/

noncomputable section
open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff NNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

/-- The finite coefficient count and the actual first-jet profile cap
are paid before reading the flow's fixed physical exponent. -/
theorem ClosedSoundProfilePrefix.completedFlow_trialBudget_of_commonCost
    {T a R Peak freq U UA B : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hT : 0 ≤ T) (hf : 1 ≤ freq) (hU : 1 ≤ U) (hB : 0 ≤ B)
    (hPeak : 0 ≤ Peak) (hPeakU : Peak ≤ Real.exp U)
    (hCost : P.CommonCostBound U UA) (hAU : UA ≤ U) (J Q H : ℝ≥0) :
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ range 4,
      (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bprofile := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let Cprofile : ℝ≥0 := 5*Real.toNNReal Bprofile
    let Cstate := 20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖
    let G := 1+Real.log freq
    let D := Q+J*max 1 J
    let tail := (Finset.Icc 3 N).card
    let A := T*(2*((D*Cprofile:ℝ≥0):ℝ)+(tail:ℝ)*((D*Cprofile:ℝ≥0):ℝ))
    let rate := 2*freq⁻¹*((D*Cprofile:ℝ≥0):ℝ)+(tail:ℝ)*(freq⁻¹)^2*((D*Cprofile:ℝ≥0):ℝ)
    let F : ℝ≥0 := max 1 (J*Real.toNNReal (1+freq*(rate*T)*Real.exp 1))
    T ≤ Real.exp U → (J:ℝ) ≤ Real.exp U → (Q:ℝ) ≤ Real.exp U →
    11*(Cstate*U) ≤ Real.log freq → (H:ℝ) ≤ Real.exp (B*G) →
    A ≤ freq ∧ rate*T ≤ 1 ∧ (F:ℝ) ≤ Real.exp ((B+5)*G) ∧
      T*(H:ℝ)*(F:ℝ)^4 ≤ Real.exp ((B+5)*G) := by
  intro Bword Bprofile Cprofile Cstate G D tail A rate F hTime hJ hQ hGate hH
  have caps := P.stateCaps_le_exp_of_commonCost hU hPeak hPeakU hCost hAU
  have hCS : 1 ≤ Cstate := by
    dsimp only [Cstate]
    linarith only [Nat.cast_nonneg (α := ℝ) N,norm_nonneg soundFibreEquiv.symm.toContinuousLinearMap]
  have scale : U ≤ Cstate*U := le_mul_of_one_le_left (zero_le_one.trans hU) hCS
  have profileCap : (Cprofile:ℝ) ≤ Real.exp (Cstate*U) := by
    simpa only [Cprofile,NNReal.coe_mul,NNReal.coe_ofNat,
      Real.coe_toNNReal Bprofile (show 0 ≤ Bprofile from caps.1)] using caps.2.2.2.1
  have count : (tail:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (show tail ≤ N by simp only [tail,Nat.card_Icc]; omega)
  have tailCap : 2+(tail:ℝ) ≤ Real.exp (Cstate*U) := calc
    _ ≤ Cstate := by
      dsimp only [Cstate]
      linarith only [count,Nat.cast_nonneg (α := ℝ) N,
        norm_nonneg soundFibreEquiv.symm.toContinuousLinearMap]
    _ ≤ Cstate*U := le_mul_of_one_le_right (zero_le_one.trans hCS) hU
    _ ≤ Real.exp (Cstate*U) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  exact preparedPacket_completedFlow_trialBudget hT hf (hU.trans scale) hB J Q Cprofile H tail
    (hTime.trans (Real.exp_le_exp.mpr scale)) (hJ.trans (Real.exp_le_exp.mpr scale))
    (hQ.trans (Real.exp_le_exp.mpr scale)) profileCap tailCap hGate hH

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 3600 in
set_option maxHeartbeats 18000000 in
/-- Construct the flow of the same actual physical representative after
paying the completed prefix's cost. The exponent `B+5` is independent of `N`. -/
theorem ClosedSoundProfilePrefix.exists_closedRepresentative_packetFlow_of_commonCost
    {T w R Peak freq U UA B : ℝ} {N : ℕ}
    (Φ : ℝ → Space ≃ₜ Space) (l : Space →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1)
    {normal a v₀ : SpaceTime → Space} {K : Set Space} {c₀ φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N (fun z => Φ z.1 z.2) normal K
      (fun z => (v₀ z,c₀ z)) φ amp (fun z => (f z.2 • a z.1,0)))
    (hT : 0 < T) (hN : 2 ≤ N) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (hU : 1 ≤ U) (hPeakU : Peak ≤ Real.exp U)
    (hCost : P.CommonCostBound U UA) (hAU : UA ≤ U) (hB : 0 ≤ B)
    (J Q M L H : ℝ≥0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Z (z : SpaceTime) := (v₀ z,c₀ z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4,
      (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bprofile := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let Cprofile : ℝ≥0 := 5*Real.toNNReal Bprofile
    let Cstate := 20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖
    let G := 1+Real.log freq
    let D := Q+J*max 1 J
    let rate := 2*freq⁻¹*((D*Cprofile:ℝ≥0):ℝ)+
      ((Finset.Icc 3 N).card:ℝ)*(freq⁻¹)^2*((D*Cprofile:ℝ≥0):ℝ)
    let F : ℝ≥0 := max 1 (J*Real.toNNReal (1+freq*(rate*T)*Real.exp 1))
    T ≤ Real.exp U → (J:ℝ) ≤ Real.exp U → (Q:ℝ) ≤ Real.exp U →
    11*(Cstate*U) ≤ Real.log freq → (H:ℝ) ≤ Real.exp (B*G) →
    ContinuousOn v₀ S → ClosedSlabFlowRegularity T X v₀ →
    (∀ x, Φ 0 x = x) →
    (∀ t ∈ I, Differentiable ℝ (Φ t : Space → Space)) →
    (∀ t ∈ I, ∀ y, φ (t,X (t,y)) = l y) →
    (∀ t ∈ I, ∀ y, HasFDerivAt (fun x => φ (t,x)) (innerSL ℝ (normal (t,y))) y) →
    (∀ t ∈ I, ∀ x, ⟪normal (t,x),a (t,x)⟫ = 0) →
    (∀ t ∈ I, LipschitzWith J (Φ t : Space → Space) ∧
      LipschitzWith J ((Φ t).symm : Space → Space)) →
    (∀ t ∈ I, ∀ x, ‖inverseFlowJacobian X (t,x)‖ ≤ J) →
    (∀ t ∈ I, LipschitzWith Q (fun x => inverseFlowJacobian X (t,x))) →
    ∀ v : SpaceTime → Space, ContDiff ℝ 2 v → ClosedBackgroundSobolevPath hT v 0 →
    EqOn v (Prod.fst ∘ Z) S →
    (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ M ∧ ‖velocityJacobian v (t,x)‖ ≤ L) →
    (∀ t ∈ I, LipschitzWith H (fun x => velocityJacobian v (t,x))) →
    rate*T ≤ 1 ∧ (1:ℝ) ≤ F ∧ (F:ℝ) ≤ Real.exp ((B+5)*G) ∧
      T*(H:ℝ)*(F:ℝ)^4 ≤ Real.exp ((B+5)*G) ∧
      Nonempty (PreparedPacketClosedFlow T v F (T*(H:ℝ)*(F:ℝ)^4)) := by
  intro I S X V Z Bword Bprofile Cprofile Cstate G D rate F hTime hJ hQ hGate hH
    hv₀ hFlow hStart hDiff hPhase hPhaseDeriv hPerp hLip hInv hInvLip v hv Pv hAgree hVelocity hJacobian
  have paid := P.completedFlow_trialBudget_of_commonCost hT.le hf hU hB
    hPeak hPeakU hCost hAU J Q H hTime hJ hQ hGate hH
  have actual := P.exists_closedRepresentative_packetFlow Φ l hl hT hN hf hPeak hAmp J Q M L H
    hv₀ hFlow hStart hDiff hPhase hPhaseDeriv hPerp hLip hInv hInvLip paid.1
    v hv Pv hAgree hVelocity hJacobian
  exact ⟨paid.2.1,actual.2.1,paid.2.2.1,paid.2.2.2,actual.2.2.2⟩

end ChaplyginBlowup.Acoustic
