import ChaplyginBlowup.SoundProfileTerminalStateResidual
import ChaplyginBlowup.SoundProfileNewtonResidualCaps
import ChaplyginBlowup.ProfileTotalJetProduct
import ChaplyginBlowup.PreparedPacketClosedPhysicalResidual
import ChaplyginBlowup.SoundProfileResidualClosedRepresentative

/-! Compute the physical residual inputs from one actual completed prefix.
The zero and first space-angle words have one fixed cap, chosen from the
finite profile coefficients before the frequency. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight

/-- The actual phase covector's zero word pays the spatial phase
derivative without an additional frequency or finite-profile loss. -/
theorem preparedPacket_phaseDerivative_le_of_totalJets
    {T A r : ℝ} {N : ℕ} {normal : SpaceTime → Space} {φ : SpaceTime → ℝ} {B : ℕ → ℝ}
    (hPhase : ∀ (t : Icc (0:ℝ) T) x,
      HasFDerivAt (fun y => φ (t,y)) ((InnerProductSpace.toDual ℝ Space) (normal (t,x))) x)
    (hJets : ProfileTotalJetBound T normal N 0 A r B) :
    ∀ (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B 0 := by
  intro t x
  rw [(hPhase t x).fderiv,(InnerProductSpace.toDual ℝ Space).norm_map]
  simpa only [norm_iteratedFDeriv_zero,profileSlabTimeSlice,iteratedDerivWithin_zero,
    Nat.add_zero,weight,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,Nat.cast_zero,
    zero_pow (by decide : (16:ℕ) ≠ 0),mul_zero,Real.exp_zero,mul_one] using
    hJets t 0 (Nat.zero_le N) x 0

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 3600 in
set_option maxHeartbeats 18000000 in
/-- The actual normalized remainder supplies both residual caps on the
closed cylinder. The momentum cap differentiates the profile only once. -/
theorem ClosedSoundProfilePrefix.closedPhaseGraph_newtonResidualCaps
    {T a R Peak freq : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hT : 0 < T) (hN : 2 ≤ N) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) (C B Hparent : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Q := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
    let J (W : SoundProfile) (t : I) (j m : ℕ) :=
      profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre W) j t m
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Sc (j : ℕ) := Hparent j+∑ i ∈ Finset.Icc 1 N, wt i j
    let Rc (j : ℕ) := ∑ k ∈ Finset.Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt
    let HC := (∑ j ∈ Finset.range 4, Sc j)+(∑ j ∈ Finset.range 3, |Rc j|)
    let Ls := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let Lv := (fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let Cmass := ‖Ls‖*(HC*weight 1 P.A P.r)
    let Cmom := ‖Lv‖*(4*(HC*weight 2 P.A P.r))
    ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S →
    EqOn normal (spatialGradient φ) Si →
    EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S →
    (∀ j ≤ 2, 0 ≤ C j ∧ 0 ≤ B j) → (∀ j ≤ 3, 0 ≤ Hparent j) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x,
      ‖orderedWordJet transverseLabelAngleAxis
        (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ B j*weight (m+j) P.A P.r) →
    ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1)
      ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) Hparent →
    0 ≤ Cmass ∧ 0 ≤ Cmom ∧
      (∀ (t : I) (y : Space × ℝ), |(Q ((t,y.1),y.2)).snd| ≤ Cmass) ∧
      ∀ (t : I) (y : Space × ℝ),
        ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom := by
  intro I S Si V Q J wt Sc Rc HC Ls Lv Cmass Cmom
    hOld hφ hNormal hGrad hExact hCB hParent hOldJet hNormalJet hParentJet
  have residual := P.stateAndResidualClosedWords hT hN hf hPeak hAmp C B Hparent
    hOld hφ hNormal hGrad hExact hCB hParent hOldJet hNormalJet hParentJet
  have hZero (t : I) : MemLp (J Q t 0 0) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J Q t 0 0) ∞ (profileCylinderMeasure 0 R) ≤ HC*weight 1 P.A P.r := by
    simpa only [Nat.add_zero,Nat.zero_add] using (residual.2.2.2.2.2.2 t 0 (by decide) 0).2.2
  have hOne (t : I) : MemLp (J Q t 0 1) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J Q t 0 1) ∞ (profileCylinderMeasure 0 R) ≤ HC*weight 2 P.A P.r := by
    simpa only [Nat.add_zero,Nat.zero_add] using (residual.2.2.2.2.2.2 t 0 (by decide) 1).2.2
  exact preparedPacketResidualCaps_of_cylinderWords (R := R)
    (C₀ := HC*weight 1 P.A P.r) (C₁ := HC*weight 2 P.A P.r) hT Q
    residual.2.2.1 residual.2.2.2.1 hZero hOne

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 3600 in
set_option maxHeartbeats 18000000 in
/-- The same finite state determines the actual mass and differentiated
momentum residuals of any differentiable closed representative. -/
theorem ClosedSoundProfilePrefix.closedPhaseGraph_physicalResidualCaps
    {T a R Peak freq dSound : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hT : 0 < T) (hN : 2 ≤ N) (hf : 1 ≤ freq) (hd : 0 < dSound) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) (C B Hparent : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Q := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
    let U (z : SpaceTime) := old z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let J (W : SoundProfile) (t : I) (j m : ℕ) :=
      profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre W) j t m
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Sc (j : ℕ) := Hparent j+∑ i ∈ Finset.Icc 1 N, wt i j
    let Rc (j : ℕ) := ∑ k ∈ Finset.Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt
    let HC := (∑ j ∈ Finset.range 4, Sc j)+(∑ j ∈ Finset.range 3, |Rc j|)
    let Ls := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let Lv := (fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
    let Cmass := ‖Ls‖*(HC*weight 1 P.A P.r)
    let Cmom := ‖Lv‖*(4*(HC*weight 2 P.A P.r))
    ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S →
    EqOn normal (spatialGradient φ) Si →
    EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S →
    (∀ j ≤ 2, 0 ≤ C j ∧ 0 ≤ B j) → (∀ j ≤ 3, 0 ≤ Hparent j) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x,
      ‖orderedWordJet transverseLabelAngleAxis
        (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ B j*weight (m+j) P.A P.r) →
    ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1)
      ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) Hparent →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((InnerProductSpace.toDual ℝ Space) (normal (t,x))) x) →
    ProfileTotalJetBound T normal 2 0 P.A P.r B →
    ∀ (v : SpaceTime → Space) (c : SpaceTime → ℝ), ContDiff ℝ 1 v → ContDiff ℝ 1 c →
    EqOn (fun z => (v z,c z)) U S → (∀ z ∈ S, dSound ≤ c z) →
    let ρ (z : SpaceTime) := (c z)⁻¹
    0 ≤ Cmass ∧ 0 ≤ Cmom ∧
      EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S ∧
      ∀ (t : I) x,
        |relativeMassResidual ρ v (t,x)| ≤ (freq⁻¹)^N*(Cmass/dSound) ∧
        ‖velocityJacobian (momentumResidual ρ v) (t,x)‖ ≤
          (freq⁻¹)^N*(freq*(max 1 (B 0)*Cmom)) := by
  intro I S Si V Q U J wt Sc Rc HC Ls Lv Cmass Cmom
    hOld hφ hNormal hGrad hExact hCB hParent hOldJet hNormalJet hParentJet
    hCov hNormalTotal v c hv hc hAgree hLower ρ
  have caps := P.closedPhaseGraph_newtonResidualCaps hT hN hf hPeak hAmp C B Hparent
    hOld hφ hNormal hGrad hExact hCB hParent hOldJet hNormalJet hParentJet
  have closed := P.stateAndResidualClosedWords hT hN hf hPeak hAmp C B Hparent
    hOld hφ hNormal hGrad hExact hCB hParent hOldJet hNormalJet hParentJet
  have hQ : ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) := closed.2.2.1
  have hJet : EqOn (fun z => freq^N • soundJetResidual (U z) (fderivWithin ℝ U S z))
      (Q ∘ phaseGraph freq φ) S := closed.2.2.2.2.1
  have identity := soundResidual_eqOn_normalizedProfile_of_closed_representative
    hT (zero_lt_one.trans_le hf).ne' N U v c φ Q
    (fun z _ => ⟨hv.differentiable one_ne_zero z,hc.differentiable one_ne_zero z⟩) hAgree hJet
  have phaseCap := preparedPacket_phaseDerivative_le_of_totalJets hCov hNormalTotal
  exact ⟨caps.1,caps.2.1,identity,
    preparedPacket_physical_residual_caps hf hd caps.1 caps.2.1 N v c φ Q hc
      hLower hφ hQ identity phaseCap caps.2.2.1 caps.2.2.2⟩

end ChaplyginBlowup.Acoustic
