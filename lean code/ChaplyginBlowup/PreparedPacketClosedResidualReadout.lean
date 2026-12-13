import ChaplyginBlowup.SoundProfileTerminalStateResidual
import ChaplyginBlowup.SoundProfileNewtonResidualCaps

/-! Read the actual normalized mass residual used by the radial envelope,
and the momentum coefficient used by the signed curvature, from one closed
finite phase graph. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 14000000 in
theorem ClosedSoundProfilePrefix.phaseGraph_normalizedResidualCaps
    {T a R Peak freq : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hT : 0 < T) (hN : 2 ≤ N) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) (C B Hparent : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Z (z : SpaceTime) := old z+∑ i ∈ Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let Q := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
    let J (A : SoundProfile) (t : I) (j m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1
      (profileSoundFibre A) j t m
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Sc (j : ℕ) := Hparent j+∑ i ∈ Icc 1 N, wt i j
    let Rc (j : ℕ) := ∑ k ∈ Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt
    let HC := (∑ j ∈ range 4, Sc j)+(∑ j ∈ range 3, |Rc j|)
    let Cmass := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*(HC*weight 1 P.A P.r)
    let Cmom := ‖(fst ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*(4*(HC*weight 2 P.A P.r))
    ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S →
    EqOn normal (spatialGradient φ) Si →
    EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S →
    (∀ j ≤ 2, 0 ≤ C j ∧ 0 ≤ B j) → (∀ j ≤ 3, 0 ≤ Hparent j) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x,
      ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤
        B j*weight (m+j) P.A P.r) →
    ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1)
      ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) Hparent →
    ContDiffOn ℝ ∞ Z S ∧ ContDiffOn ℝ ∞ Q Ω ∧
    EqOn (fun z => freq^N • soundJetResidual (Z z) (fderivWithin ℝ Z S z)) (Q ∘ phaseGraph freq φ) S ∧
    0 ≤ Cmass ∧ 0 ≤ Cmom ∧
    (∀ z ∈ S, |(Q (phaseGraph freq φ z)).snd| ≤ Cmass) ∧
    ∀ (t : I) (y : Space × ℝ), ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom := by
  intro I S Si Ω V Z Q J wt Sc Rc HC Cmass Cmom hOld hφ hNormal hGrad hExact hCB hParent hOldJet hbJet hParentJet
  obtain ⟨_,hZ,hQ,hPer,hEq,_,hWords⟩ := P.stateAndResidualClosedWords hT hN hf hPeak hAmp C B Hparent
    hOld hφ hNormal hGrad hExact hCB hParent hOldJet hbJet hParentJet
  have hCap := preparedPacketResidualCaps_of_cylinderWords
    (R := R) (C₀ := HC*weight 1 P.A P.r) (C₁ := HC*weight 2 P.A P.r) hT Q hQ hPer
    (fun t => by simpa only [Nat.zero_add] using (hWords t 0 (by decide) 0).2.2)
    (fun t => by simpa only [Nat.add_zero,one_add_one_eq_two] using (hWords t 0 (by decide) 1).2.2)
  obtain ⟨hm,he,hMass,hMom⟩ := hCap
  refine ⟨hZ,hQ,hEq,hm,he,?_,hMom⟩
  rintro ⟨t,x⟩ ht
  exact hMass ⟨t,ht.1⟩ (x,freq*φ (t,x))

end ChaplyginBlowup.Acoustic
