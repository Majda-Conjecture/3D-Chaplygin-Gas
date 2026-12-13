import ChaplyginBlowup.PreparedPacketEffectiveCurvatureMargin
import ChaplyginBlowup.PreparedPacketNormalizedPhysicalResidual
import ChaplyginBlowup.PreparedPacketResidualGeneralSoundFrequency

/-! Proposition 5.6: pay the mass residual, its momentum counterpart and the
enthalpy remainder on the same physical graph used for the Newton trial. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray

set_option maxHeartbeats 12000000 in
theorem preparedPacket_trialCurvature_of_normalizedResidual
    {T freq Y P d η B Rmean C₀ C₁ J Remainder Kparent Kleading : ℝ}
    (hT : 0 < T) (hf : 1 ≤ freq) (hY : 1 ≤ Y) (hScale : Y^4 = freq) (hP : 2 ≤ P)
    (hd : 0 < d) (hη : 0 < η) (hη₈ : η < 1/8)
    (hMassGate : 12/freq ≤ η) (hTailGate : 8/Y ≤ η)
    (hJ : 0 ≤ J) (hTail : 0 ≤ Remainder) (hParent : 0 ≤ Kparent) (hLeading : 0 ≤ Kleading)
    (hTPay : T ≤ Y) (hdPay : d⁻¹ ≤ Y) (hBPay : B ≤ Y) (hJPay : J ≤ Y) (hTailPay : Remainder ≤ Y)
    (N : ℕ) (hN : 6 ≤ N) (c φ : SpaceTime → ℝ) (v : SpaceTime → Space) (Q : SoundProfile)
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let ρ (w : SpaceTime) := (c w)⁻¹
    let Cmass := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*C₀
    let Cmom := ‖(fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*(4*C₁)
    let M := (freq⁻¹)^N*(Cmass/d)
    let E := (freq⁻¹)^N*(freq*(max 1 B*Cmom))
    let Ktail := Remainder*(freq⁻¹+(freq^2)⁻¹)
    let K := Kparent+Kleading+Ktail+(M*J+E)
    Cmass ≤ Y → Cmom ≤ Y →
    (∀ z ∈ S, d ≤ c z ∧ c z ∈ Icc P⁻¹ P) →
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) →
    EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S →
    (∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B) →
    (∀ z ∈ S, Function.Periodic (fun θ => Q (z,θ)) (2*Real.pi)) →
    (∀ t : I, let A := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre Q) 0 t 0
      MemLp A ∞ (profileCylinderMeasure 0 Rmean) ∧ lpNorm A ∞ (profileCylinderMeasure 0 Rmean) ≤ C₀) →
    (∀ t : I, let A := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre Q) 0 t 1
      MemLp A ∞ (profileCylinderMeasure 0 Rmean) ∧ lpNorm A ∞ (profileCylinderMeasure 0 Rmean) ≤ C₁) →
    (∀ (t : I) x, ‖velocityJacobian v (t,x)‖ ≤ J) →
    (∀ (t : I) (x q : Space),
      ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (t,x) q,q⟫ ≤
        (Kparent+Kleading+Ktail)*‖q‖^2) →
    Kparent*T^2/Real.pi^2 ≤ 1-4*η → Kleading*T^2/Real.pi^2 ≤ η/2 →
    0 ≤ M ∧ M ≤ 1 ∧ 0 ≤ K ∧
    (∀ (t : I) x, |relativeMassResidual ρ v (t,x)| ≤ M) ∧
    T*M ≤ η ∧ ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M ∧
    (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v z q,q⟫ ≤ K*‖q‖^2) ∧
    K*T^2/Real.pi^2 ≤ 1-3*η ∧
    2*η ≤ 1-(K*T^2/Real.pi^2)*Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ∧
    (T/Real.pi)*Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v/2) ≤ T := by
  intro I S ρ Cmass Cmom M E Ktail K hMassPay hMomPay state hφ hQ hIdentity hPhase hPer h₀ h₁ hJac hH
    hParentPay hLeadPay
  obtain ⟨hMass,hMom,hMassProfile,hMomentumProfile⟩ :=
    preparedPacketResidualCaps_of_cylinderWords (R := Rmean) (C₀ := C₀) (C₁ := C₁) hT Q hQ hPer h₀ h₁
  have hFrequency := preparedPacket_residual_margins_of_quarter_frequency_with_sound_lower
    hf hY hScale hη hMassGate hTailGate hd hdPay hT.le hTPay hBPay hMass hMassPay hMom hMomPay
    hJ hJPay hTail hTailPay N hN
  have hResidual := preparedPacket_normalizedPhysicalResidual_caps hf hd hMom N v c φ Q
    (hc.of_le (by norm_num)) (fun z hz => (state z hz).1) hφ hQ hIdentity hPhase hMassProfile hMomentumProfile
  have hFreqPos := zero_lt_one.trans_le hf
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hE : 0 ≤ E := by
    have hB : 0 ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
    dsimp only [E]
    positivity
  have hKtail : 0 ≤ Ktail := by dsimp only [Ktail]; positivity
  have hCaps (t : I) (x : Space) :
      |relativeMassResidual ρ v (t,x)| ≤ M ∧ ‖velocityJacobian (momentumResidual ρ v) (t,x)‖ ≤ E ∧
        ‖velocityJacobian v (t,x)‖ ≤ J :=
    ⟨(hResidual t x).1,(hResidual t x).2,hJac t x⟩
  obtain ⟨_,_,_,hK,hSigned,hIntegral,hCurv,hStrict,hPoincare⟩ :=
    preparedPacket_effectiveCurvatureMargin_of_closed_readouts hT hP hη hη₈ hJ hM hE hParent hLeading hKtail
      c v hc hv Pc Pv (fun t x => (state (t,x) ⟨t.property,mem_univ x⟩).2)
      hCaps hH hParentPay hLeadPay hFrequency.2.2.2 hFrequency.2.1 hFrequency.2.2.1
  have hSignedAE : ∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v z q,q⟫ ≤ K*‖q‖^2 :=
    ae_slab_of_forall_interior (T := T) fun z hz => hSigned ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2
  exact ⟨hM,hFrequency.1,hK,fun t x => (hCaps t x).1,hFrequency.2.1,hIntegral,hSignedAE,hCurv,hStrict,hPoincare⟩

end ChaplyginBlowup.Acoustic
