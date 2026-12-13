import ChaplyginBlowup.SoundProfilePreparedClosedFlowWithCovectorNorm
import ChaplyginBlowup.PreparedPacketClosedFlowTrialBudget

/-! The actual flow of the completed finite state reaches the logarithmic
Newton budget at the same threshold that controls its lifted variation. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight Seed

set_option maxHeartbeats 12500000 in
theorem ClosedSoundProfilePrefix.exists_preparedClosedFlow_at_profileFrequencyGate
    {T a R Peak freq W B : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) {N : ℕ} (hN : 2 ≤ N)
    (Φ₀ : ℝ → Space ≃ₜ Space) {normal amplitude v₀ : SpaceTime → Space} {c₀ φ : SpaceTime → ℝ}
    {K : Set Space} {amp : Icc (0:ℝ) T → ℝ} {f : ℝ → ℝ}
    (P : ClosedSoundProfilePrefix T a R N N (fun z => Φ₀ z.1 z.2) normal K (fun z => (v₀ z,c₀ z)) φ amp
      (fun z => (f z.2 • amplitude z.1,0)))
    (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (l : Space →L[ℝ] ℝ) (J Q M L H : ℝ≥0) (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (hW : 1 ≤ W) (hB : 0 ≤ B) :
    let G := 1+Real.log freq
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ₀ z.1 z.2
    let U (z : SpaceTime) : SoundState := (v₀ z,c₀ z)+∑ i ∈ Finset.Icc 1 N,
      (freq⁻¹)^i • (P.mean i z+P.oscillation i (phaseGraph freq φ z))
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let C := Real.toNNReal (5*Bflow)
    let tail := (Finset.Icc 3 N).card
    ContinuousOn v₀ S → ClosedSlabFlowRegularity T X v₀ → (∀ x, Φ₀ 0 x = x) →
    (∀ t : I, Differentiable ℝ (Φ₀ t : Space → Space)) → (∀ t : I, Differentiable ℝ ((Φ₀ t).symm : Space → Space)) →
    (∀ (t : I) y, φ (t,X (t,y)) = l y) →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((toDual ℝ Space) (normal (t,x))) x) →
    (∀ (t : I) x, ⟪normal (t,x),amplitude (t,x)⟫ = 0) →
    (∀ t : I, LipschitzWith J (Φ₀ t : Space → Space) ∧ LipschitzWith J ((Φ₀ t).symm : Space → Space)) →
    (∀ (t : I) x, ‖inverseFlowJacobian X (t,x)‖ ≤ J) →
    (∀ t : I, LipschitzWith Q (fun x => inverseFlowJacobian X (t,x))) →
    T ≤ Real.exp W → ‖l‖ ≤ Real.exp W → (J:ℝ) ≤ Real.exp W → (Q:ℝ) ≤ Real.exp W →
    (C:ℝ) ≤ Real.exp W → 2+(tail:ℝ) ≤ Real.exp W → 11*W ≤ Real.log freq →
    EqOn (fun z => (v z,c z)) U S → ContDiff ℝ 2 v → ClosedBackgroundSobolevPath hT v 0 →
    (∀ (t : I) x, ‖v (t,x)‖ ≤ M ∧ ‖velocityJacobian v (t,x)‖ ≤ L) →
    (∀ t : I, LipschitzWith H (fun x => velocityJacobian v (t,x))) → (H:ℝ) ≤ Real.exp (B*G) →
    ∃ F : ℝ≥0, 1 ≤ F ∧ (F:ℝ) ≤ Real.exp ((B+5)*G) ∧
      T*(H:ℝ)*(F:ℝ)^4 ≤ Real.exp ((B+5)*G) ∧ Nonempty (PreparedPacketClosedFlow T v F (T*(H:ℝ)*(F:ℝ)^4)) := by
  intro G I S X U Bword Bflow C tail hv₀ hOld hInit hX hY hPhase hNormal hPerp hLip hInv hInvLip
    hTW hLW hJW hQW hCW hTail hGate hState hv Pv hCaps hGrad hH
  let D := Q+J*max 1 J
  let k := max 1 ‖l‖
  let rate := k*(2*freq⁻¹*((D*C:ℝ≥0):ℝ)+(tail:ℝ)*(freq⁻¹)^2*((D*C:ℝ≥0):ℝ))
  let F := max 1 (J*Real.toNNReal (1+(freq*k)*(rate*T)*Real.exp 1))
  have ⟨hA,hCap⟩ := preparedPacket_phaseFlow_prefrequencyCaps hT.le hW J Q C tail hTW hLW hJW hQW hCW hTail
  have h7 : Real.exp (7*W) ≤ Real.exp (11*W) := Real.exp_le_exp.mpr (by linarith only [hW])
  have h11 : Real.exp W ≤ Real.exp (11*W) := Real.exp_le_exp.mpr (by linarith only [hW])
  obtain ⟨hRate,hF,hFlowBudget⟩ := preparedPacket_phaseFlow_trialBudget_of_log_threshold hf hT.le (norm_nonneg l)
    hB J D C H tail (U := 11*W) (Ξ := 1) (by rwa [mul_one]) (by simpa only [mul_one] using hA.trans h7)
    (by simpa only [mul_one] using hCap) (by simpa only [mul_one] using hTW.trans h11) hH
  have hActual := P.exists_preparedClosedFlow_of_completedPrefix_with_covector_norm hT hf hN Φ₀ hPeak hAmp
    l J Q M L H v c hv₀ hOld hInit hX hY hPhase hNormal hPerp hLip hInv hInvLip hRate hState hv Pv hCaps hGrad
  exact ⟨F,le_max_left _ _,hF,hFlowBudget,hActual⟩

end ChaplyginBlowup.Acoustic
