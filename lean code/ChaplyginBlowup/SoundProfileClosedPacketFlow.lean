import ChaplyginBlowup.SoundProfileCompletedNewtonReadouts
import ChaplyginBlowup.PreparedPacketNewtonInputReadouts
import ChaplyginBlowup.PreparedPacketClosedFlowTrialBudget

/-! Construct the flow of the same physical velocity represented by the
completed finite packet. Its first-order profile cost is read from the
actual closed coefficient arrays before selecting the frequency. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff NNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open Seed DerivativeWeight

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 3600 in
set_option maxHeartbeats 18000000 in
/-- The first transverse wave cancels in the lifted phase velocity.
All other first jets are read from this same prefix, and the closed flow
is constructed for any physical representative of its finite velocity. -/
theorem ClosedSoundProfilePrefix.exists_closedRepresentative_packetFlow
    {T w R Peak freq : ℝ} {N : ℕ}
    (Φ : ℝ → Space ≃ₜ Space) (l : Space →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1)
    {normal a v₀ : SpaceTime → Space} {K : Set Space} {c₀ φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N (fun z => Φ z.1 z.2) normal K
      (fun z => (v₀ z,c₀ z)) φ amp (fun z => (f z.2 • a z.1,0)))
    (hT : 0 < T) (hN : 2 ≤ N) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) (J Q M L H : ℝ≥0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) := (v₀ z,c₀ z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4,
      (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bprofile := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let Cprofile : ℝ≥0 := 5*Real.toNNReal Bprofile
    let D := Q+J*max 1 J
    let A := T*(2*((D*Cprofile:ℝ≥0):ℝ)+((Finset.Icc 3 N).card:ℝ)*((D*Cprofile:ℝ≥0):ℝ))
    let rate := 2*freq⁻¹*((D*Cprofile:ℝ≥0):ℝ)+
      ((Finset.Icc 3 N).card:ℝ)*(freq⁻¹)^2*((D*Cprofile:ℝ≥0):ℝ)
    let F : ℝ≥0 := max 1 (J*Real.toNNReal (1+freq*(rate*T)*Real.exp 1))
    let cap := max 1 ((J:ℝ)*(1+A*Real.exp 1))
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
    A ≤ freq →
    ∀ v : SpaceTime → Space, ContDiff ℝ 2 v → ClosedBackgroundSobolevPath hT v 0 →
    EqOn v (Prod.fst ∘ U) S →
    (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ M ∧ ‖velocityJacobian v (t,x)‖ ≤ L) →
    (∀ t ∈ I, LipschitzWith H (fun x => velocityJacobian v (t,x))) →
    rate*T ≤ 1 ∧ (1:ℝ) ≤ F ∧ (F:ℝ) ≤ cap ∧
      Nonempty (PreparedPacketClosedFlow T v F (T*(H:ℝ)*(F:ℝ)^4)) := by
  intro I S X V U Bword Bprofile Cprofile D A rate F cap
    hv₀ hFlow hStart hDiff hPhase hPhaseDeriv hPerp hLip hInv hInvLip hGate v hv Pv hAgree hVelocity hJacobian
  have readout := P.preparedLevelReadouts hT hPeak hAmp
  have profileCaps := preparedPacket_profileBound_of_closed_words hT V
    (Real.toNNReal Bprofile) (Real.toNNReal Bprofile)
    (fun i hi => (P.completedStateWords hT hAmp i hi).1)
    (fun i hi t y => by
      simp only [ite_self,Real.coe_toNNReal _ (show 0 ≤ Bprofile from readout.2.1)]
      exact readout.2.2.2 i hi t y)
  have transverse (t : ℝ) (ht : t ∈ I) (x : Space) (θ : ℝ) :
      ⟪normal (t,x),(V 1 ((t,x),θ)).fst⟫ = 0 := by
    simp only [V,P.mean_first_zero,P.first_eq,Pi.zero_apply,zero_add,
      real_inner_smul_right,hPerp t ht x,mul_zero]
  have head := preparedPacket_pulled_firstProfile_transverse Φ v₀ hFlow φ normal l V
    hDiff hPhase hPhaseDeriv transverse
  have velocityRead : EqOn v
      (fun z => v₀ z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • (V i (phaseGraph freq φ z)).fst) S :=
    fun z hz => by
      simpa only [Function.comp_apply,U,Prod.fst_add,Prod.fst_sum,Prod.smul_fst] using hAgree hz
  have budget : rate*T ≤ 1 ∧ (F:ℝ) ≤ cap :=
    preparedPacket_profileFlow_budgets hT.le hf N J Q Cprofile Cprofile hGate
  exact ⟨budget.1,NNReal.coe_le_coe.mpr (show (1:ℝ≥0) ≤ F from le_max_left _ _),budget.2,
    exists_preparedPacket_closedFlow_of_profile_jets hT hf hN V l hl v₀ v φ Φ
      J Q Cprofile Cprofile M L H hv₀ hFlow hStart hDiff hPhase hLip hInv hInvLip head
      (fun i hi => ⟨(P.completedStateWords hT hAmp i hi).1.of_le (by simp),profileCaps i hi⟩)
      budget.1 velocityRead hv Pv hVelocity hJacobian⟩

/-- Pay the actual flow's two costs with one frequency threshold. The
final exponent depends on the fixed velocity-derivative exponent, while
all finite-prefix costs occur in the earlier scalar `Uscale`. -/
theorem preparedPacket_completedFlow_trialBudget
    {T freq Uscale B : ℝ} (hT : 0 ≤ T) (hf : 1 ≤ freq) (hU : 1 ≤ Uscale) (hB : 0 ≤ B)
    (J Q C H : ℝ≥0) (tail : ℕ) :
    let G := 1+Real.log freq
    let D := Q+J*max 1 J
    let A := T*(2*((D*C:ℝ≥0):ℝ)+(tail:ℝ)*((D*C:ℝ≥0):ℝ))
    let rate := 2*freq⁻¹*((D*C:ℝ≥0):ℝ)+(tail:ℝ)*(freq⁻¹)^2*((D*C:ℝ≥0):ℝ)
    let F : ℝ≥0 := max 1 (J*Real.toNNReal (1+freq*(rate*T)*Real.exp 1))
    T ≤ Real.exp Uscale → (J:ℝ) ≤ Real.exp Uscale → (Q:ℝ) ≤ Real.exp Uscale →
    (C:ℝ) ≤ Real.exp Uscale → 2+(tail:ℝ) ≤ Real.exp Uscale →
    11*Uscale ≤ Real.log freq → (H:ℝ) ≤ Real.exp (B*G) →
    A ≤ freq ∧ rate*T ≤ 1 ∧ (F:ℝ) ≤ Real.exp ((B+5)*G) ∧
      T*(H:ℝ)*(F:ℝ)^4 ≤ Real.exp ((B+5)*G) := by
  intro G D A rate F hTime hJ hQ hC hTail hGate hH
  have pref := preparedPacket_phaseFlow_prefrequencyCaps (phase := 1) hT hU J Q C tail
    hTime (Real.one_le_exp (zero_le_one.trans hU)) hJ hQ hC hTail
  have hAeq : (2+(tail:ℝ))*((D*C:ℝ≥0):ℝ)*T = A := by dsimp only [A]; ring
  have paid : A ≤ Real.exp (7*Uscale) ∧
      max 1 ((J:ℝ)*(1+A*Real.exp 1)) ≤ Real.exp (11*Uscale) := by
    rw [← hAeq]
    simpa only [max_self,one_mul] using pref
  have hA : A ≤ Real.exp (11*Uscale) := paid.1.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num : (7:ℝ) ≤ 11) (zero_le_one.trans hU)))
  have trial : rate*T ≤ 1 ∧ (F:ℝ) ≤ Real.exp ((B+5)*G) ∧
      T*(H:ℝ)*(F:ℝ)^4 ≤ Real.exp ((B+5)*G) := by
    simpa only [max_self,one_mul,mul_one] using
      preparedPacket_phaseFlow_trialBudget_of_log_threshold (U := 11) (Ξ := Uscale) (phase := 1)
        hf hT zero_le_one hB J D C H tail hGate
        (by simpa only [max_self,one_mul,← hAeq] using hA)
        (by simpa only [max_self,one_mul,← hAeq] using paid.2)
        (hTime.trans (Real.exp_le_exp.mpr
          (le_mul_of_one_le_left (zero_le_one.trans hU) (by norm_num : (1:ℝ) ≤ 11)))) hH
  exact ⟨hA.trans ((Real.exp_le_exp.mpr hGate).trans_eq (Real.exp_log (zero_lt_one.trans_le hf))),trial⟩

end ChaplyginBlowup.Acoustic
