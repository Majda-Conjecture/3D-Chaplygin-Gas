import ChaplyginBlowup.PreparedPacketClosedFlowWithCovectorNorm
import ChaplyginBlowup.SoundProfileClosedLevelFirstOrder

/-! Construct the approximate particle flow from the same completed
profiles that define the Newton graph. The leading profile stays in
the kernel of the initial phase covector in the old labels. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight Seed

set_option maxHeartbeats 13500000 in
theorem ClosedSoundProfilePrefix.exists_preparedClosedFlow_of_completedPrefix_with_covector_norm
    {T a R Peak freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) {N : ℕ} (hN : 2 ≤ N)
    (Φ₀ : ℝ → Space ≃ₜ Space) {normal amplitude v₀ : SpaceTime → Space} {c₀ φ : SpaceTime → ℝ}
    {K : Set Space} {amp : Icc (0:ℝ) T → ℝ} {f : ℝ → ℝ}
    (P : ClosedSoundProfilePrefix T a R N N (fun z => Φ₀ z.1 z.2) normal K (fun z => (v₀ z,c₀ z)) φ amp
      (fun z => (f z.2 • amplitude z.1,0)))
    (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (l : Space →L[ℝ] ℝ) (J Q M L H : ℝ≥0) (v : SpaceTime → Space) (c : SpaceTime → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ₀ z.1 z.2
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) : SoundState := (v₀ z,c₀ z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let C := Real.toNNReal (5*Bflow)
    let D := Q+J*max 1 J
    let rate := max 1 ‖l‖*(2*freq⁻¹*((D*C:ℝ≥0):ℝ)+((Finset.Icc 3 N).card:ℝ)*(freq⁻¹)^2*((D*C:ℝ≥0):ℝ))
    let Kflow := max 1 (J*Real.toNNReal (1+(freq*max 1 ‖l‖)*(rate*T)*Real.exp 1))
    ContinuousOn v₀ S → ClosedSlabFlowRegularity T X v₀ → (∀ x, Φ₀ 0 x = x) →
    (∀ t : I, Differentiable ℝ (Φ₀ t : Space → Space)) → (∀ t : I, Differentiable ℝ ((Φ₀ t).symm : Space → Space)) →
    (∀ (t : I) y, φ (t,X (t,y)) = l y) →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((toDual ℝ Space) (normal (t,x))) x) →
    (∀ (t : I) x, ⟪normal (t,x),amplitude (t,x)⟫ = 0) →
    (∀ t : I, LipschitzWith J (Φ₀ t : Space → Space) ∧ LipschitzWith J ((Φ₀ t).symm : Space → Space)) →
    (∀ (t : I) x, ‖inverseFlowJacobian X (t,x)‖ ≤ J) →
    (∀ t : I, LipschitzWith Q (fun x => inverseFlowJacobian X (t,x))) →
    rate*T ≤ 1 → EqOn (fun z => (v z,c z)) U S →
    ContDiff ℝ 2 v → ClosedBackgroundSobolevPath hT v 0 →
    (∀ (t : I) x, ‖v (t,x)‖ ≤ M ∧ ‖velocityJacobian v (t,x)‖ ≤ L) →
    (∀ t : I, LipschitzWith H (fun x => velocityJacobian v (t,x))) →
    Nonempty (PreparedPacketClosedFlow T v Kflow (T*(H:ℝ)*(Kflow:ℝ)^4)) := by
  intro I S X V U Bword Bflow C D rate Kflow hv₀ hOld hInit hX hY hPhase hNormal hPerp hLip hInv hInvLip
    hRate hState hv Pv hCaps hGrad
  have hLead (t : I) (x : Space) (θ : ℝ) : ⟪normal (t,x),(V 1 ((t,x),θ)).fst⟫ = 0 := by
    simp only [V,P.mean_first_zero,Pi.zero_apply,zero_add,P.first_eq,real_inner_smul_right,hPerp,mul_zero]
  have head := preparedPacket_pulledLeadingVelocity_perpendicular Φ₀ φ normal l V hX hY hPhase hNormal hLead
  obtain ⟨hB,hBounds⟩ := P.closedLevel_firstOrder hT hPeak hAmp
  have hC : (C:ℝ) = 5*Bflow := Real.coe_toNNReal _ (by positivity)
  have hProfiles (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
      ContDiffOn ℝ 1 (V i) (S ×ˢ (univ : Set ℝ)) ∧
      ∀ z ∈ S ×ˢ (univ : Set ℝ), ‖V i z‖ ≤ C ∧ ‖fderivWithin ℝ (V i) (S ×ˢ (univ : Set ℝ)) z‖ ≤ C := by
    refine ⟨((P.completedStateWords hT hAmp i hi).1).of_le (by simp),?_⟩
    intro z hz
    obtain ⟨hVal,hDer⟩ := hBounds i hi z hz
    rw [hC]
    exact ⟨hVal.trans (by linarith only [hB]),hDer⟩
  have hVel : EqOn v (fun z => v₀ z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • (V i (phaseGraph freq φ z)).fst) S := by
    intro z hz
    have h := congrArg (ContinuousLinearMap.fst ℝ Space ℝ) (hState hz)
    change (ContinuousLinearMap.fst ℝ Space ℝ) (v z,c z) =
      (ContinuousLinearMap.fst ℝ Space ℝ) ((v₀ z,c₀ z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)) at h
    simp only [map_add,map_sum,map_smul] at h
    exact h
  exact exists_preparedPacket_closedFlow_of_profile_jets_with_covector_norm hT hf hN V l v₀ v φ Φ₀ J Q C C M L H
    hv₀ hOld hInit (fun t ht => hX ⟨t,ht⟩) (fun t ht => hPhase ⟨t,ht⟩) (fun t ht => hLip ⟨t,ht⟩)
    (fun t ht => hInv ⟨t,ht⟩) (fun t ht => hInvLip ⟨t,ht⟩) (fun t ht => head ⟨t,ht⟩)
    (fun i hi => by simpa only [ite_self] using hProfiles i hi) hRate hVel hv Pv
    (fun t ht => hCaps ⟨t,ht⟩) (fun t ht => hGrad ⟨t,ht⟩)

end ChaplyginBlowup.Acoustic
