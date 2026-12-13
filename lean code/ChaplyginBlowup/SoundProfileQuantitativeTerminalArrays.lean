import ChaplyginBlowup.SoundProfileTerminalResidualExponentialCost
import ChaplyginBlowup.SoundProfileClosedCostInduction
import ChaplyginBlowup.SoundProfileFiniteOutputWeight

/-! The state and normalized remainder of the same completed expansion
inherit the coefficient bound on the original weighted cylinder. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 8000000 in
theorem ClosedSoundProfilePrefix.stateAndResidualClosedWords_of_commonCost :
    ∃ Cshift : ℝ, 1 ≤ Cshift ∧
    ∀ {T a R Peak freq U UA : ℝ} {N : ℕ}
      {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
      {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
      (hT : 0 < T) (hN : 2 ≤ N) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
      (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) (hUA : 1 ≤ UA) (hAU : UA ≤ U)
      (hPeakU : Peak ≤ Real.exp U) (hCost : P.CommonCostBound U UA) (C B Hparent : ℕ → ℝ),
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let Ω := S ×ˢ (univ : Set ℝ)
      let d := transverseLabelAngleAxis
      let Z₀ (z : SpaceTime) := old z-((0,1):SoundState)
      let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
      let Z (z : SpaceTime) := old z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
      let F (z : SpaceTime × ℝ) := Z₀ z.1+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i z
      let Q := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
      let J (W : SoundProfile) (t : I) (j m : ℕ) := profileSlabTimeWordJet d 1 (profileSoundFibre W) j t m
      let Vlog := Cshift*(1020+3*((N:ℝ)+1))*U
      let bound (m : ℕ) := Real.exp Vlog*weight m (2*UA) (Real.exp Vlog)
      ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S →
      EqOn normal (spatialGradient φ) Si →
      EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S →
      (∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ 0 ≤ B j ∧ B j ≤ Real.exp U) →
      (∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U) →
      (∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) →
      (∀ (t : I) j, j ≤ 2 → ∀ m x,
        ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ B j*weight (m+j) P.A P.r) →
      ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1) (Z₀ ∘ Prod.fst) Hparent →
      ContDiffOn ℝ ∞ Z S ∧ ContDiffOn ℝ ∞ Q Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => Q (z,θ)) (2*Real.pi)) ∧
      EqOn (fun z => freq^N • soundJetResidual (Z z) (fderivWithin ℝ Z S z)) (Q ∘ phaseGraph freq φ) S ∧
      (∀ (t : I) j, j ≤ 3 → ∀ m, let jf := J F t j m
        MemLp jf 2 (profileCylinderMeasure a R) ∧ lpNorm jf 2 (profileCylinderMeasure a R) ≤ bound m ∧
        MemLp jf ∞ (profileCylinderMeasure 0 R) ∧ lpNorm jf ∞ (profileCylinderMeasure 0 R) ≤ bound m) ∧
      (∀ (t : I) j, j ≤ 2 → ∀ m, let jq := J Q t j m
        MemLp jq 2 (profileCylinderMeasure a R) ∧ lpNorm jq 2 (profileCylinderMeasure a R) ≤ bound m ∧
        MemLp jq ∞ (profileCylinderMeasure 0 R) ∧ lpNorm jq ∞ (profileCylinderMeasure 0 R) ≤ bound m) := by
  obtain ⟨Cshift,hC,shift⟩ := finiteProfileTimeShift_to_outputWeight
  refine ⟨Cshift,hC,?_⟩
  intro T a R Peak freq U UA N X normal K old φ amp leading P hT hN hf hPeak hAmp hUA hAU hPeakU hCost C B Hparent
    I S Si Ω d Z₀ V Z F Q J Vlog bound hOld hφ hNormal hGrad hExact hCB hPar hOldJet hNormalJet hParJet
  obtain ⟨_,hZ,hQ,hQper,hId,hF,hResid⟩ := P.stateAndResidualClosedWords hT hN hf hPeak hAmp C B Hparent
    hOld hφ hNormal hGrad hExact (fun j hj => ⟨(hCB j hj).1.1,(hCB j hj).2.1⟩) (fun j hj => (hPar j hj).1)
    hOldJet hNormalJet hParJet
  let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
  let Sc (j : ℕ) := Hparent j+∑ i ∈ Finset.Icc 1 N, wt i j
  let Rc (j : ℕ) := ∑ k ∈ Finset.Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt
  let HC := (∑ j ∈ Finset.range 4, Sc j)+(∑ j ∈ Finset.range 3, |Rc j|)
  let U' := (1020+3*((N:ℝ)+1))*U
  have hU := hUA.trans hAU
  obtain ⟨hHC₀,hHC⟩ : 0 ≤ HC ∧ HC ≤ Real.exp U' := P.stateAndResidualCost_le_exp hU hPeak hPeakU
    C B Hparent hCB hPar (fun i hi j _ => hCost.2.2 i (Finset.mem_Icc.mp hi).2 j)
  have hUU' : U ≤ U' := le_mul_of_one_le_left (zero_le_one.trans hU)
    (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have hR' := hCost.2.1.trans (Real.exp_le_exp.mpr hUU')
  have hPay (m l : ℕ) (hl : l ≤ 3) : HC*weight (m+l) P.A P.r ≤ bound m := by
    have h := shift hUA (hAU.trans hUU') P.exponent_nonneg hCost.1 P.radius_one_le hR' hHC₀ hHC m l hl
    have hV : Cshift*U' = Vlog := by dsimp only [U',Vlog]; ring
    rw [hV] at h
    exact h
  refine ⟨hZ,hQ,hQper,hId,?_,?_⟩
  · intro t j hj m
    have hRead := hF t j hj m
    obtain ⟨hm2,hb2,hmInf,hbInf⟩ := (show MemLp (J F t j m) 2 (profileCylinderMeasure a R) ∧
      lpNorm (J F t j m) 2 (profileCylinderMeasure a R) ≤ HC*weight (m+j) P.A P.r ∧
      MemLp (J F t j m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J F t j m) ∞ (profileCylinderMeasure 0 R) ≤ HC*weight (m+j) P.A P.r from by
        simpa only [inv_one] using hRead)
    exact ⟨hm2,hb2.trans (hPay m j hj),hmInf,hbInf.trans (hPay m j hj)⟩
  · intro t j hj m
    obtain ⟨hm2,hb2,hmInf,hbInf⟩ := hResid t j hj m
    have hStep : HC*weight (m+j+1) P.A P.r ≤ bound m := by
      rw [Nat.add_assoc]
      exact hPay m (j+1) (Nat.succ_le_succ hj)
    exact ⟨hm2,hb2.trans hStep,hmInf,hbInf.trans hStep⟩

end ChaplyginBlowup.Acoustic
