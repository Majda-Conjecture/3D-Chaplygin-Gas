import ChaplyginBlowup.SoundProfileFiniteRecursionPrefix
import ChaplyginBlowup.SoundProfileActualNormalizedResidualBudget
import ChaplyginBlowup.SoundProfileFiniteStateBudget

/-! Read the state and the normalized residual of the same completed
finite family. The last slow term uses the terminal profile through
time grade three. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

set_option maxHeartbeats 26000000 in
theorem ClosedSoundProfilePrefix.stateAndResidualClosedWords {T a R Peak freq : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hT : 0 < T) (hN : 2 ≤ N) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) (C B Hparent : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let levels := Finset.Icc 1 N
    let powers := Finset.Icc N (2*N)
    let d := transverseLabelAngleAxis
    let Z₀ (z : SpaceTime) := old z-((0,1):SoundState)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Sc (j : ℕ) := Hparent j+∑ i ∈ levels, wt i j
    let Rc (j : ℕ) := ∑ k ∈ powers, closedProfileResidualCoefficientCost N k j C B wt wt
    let HC := (∑ j ∈ Finset.range 4, Sc j)+(∑ j ∈ Finset.range 3, |Rc j|)
    let U (z : SpaceTime) := old z+∑ i ∈ levels, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let F (z : SpaceTime × ℝ) := Z₀ z.1+∑ i ∈ levels, (freq⁻¹)^i • V i z
    let Q := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
    let J (W : SoundProfile) (t : I) (j m : ℕ) := profileSlabTimeWordJet d 1 (profileSoundFibre W) j t m
    ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S →
    EqOn normal (spatialGradient φ) Si →
    EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S →
    (∀ j ≤ 2, 0 ≤ C j ∧ 0 ≤ B j) → (∀ j ≤ 3, 0 ≤ Hparent j) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ B j*weight (m+j) P.A P.r) →
    ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1) (Z₀ ∘ Prod.fst) Hparent →
    0 ≤ HC ∧ ContDiffOn ℝ ∞ U S ∧ ContDiffOn ℝ ∞ Q Ω ∧
    (∀ z ∈ S, Function.Periodic (fun θ => Q (z,θ)) (2*Real.pi)) ∧
    EqOn (fun z => freq^N • soundJetResidual (U z) (fderivWithin ℝ U S z)) (Q ∘ phaseGraph freq φ) S ∧
    ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1) F (fun _ => HC) ∧
    (∀ (t : I) j, j ≤ 2 → ∀ m, let jq := J Q t j m
      let cap := HC*weight (m+j+1) P.A P.r
      MemLp jq 2 (profileCylinderMeasure a R) ∧ lpNorm jq 2 (profileCylinderMeasure a R) ≤ cap ∧
      MemLp jq ∞ (profileCylinderMeasure 0 R) ∧ lpNorm jq ∞ (profileCylinderMeasure 0 R) ≤ cap) := by
  intro I S Si Ω levels powers d Z₀ V wt Sc Rc HC U F Q J hOld hφ hb hGrad hExact hCB hParent
    hOldJet hbJet hParentJet
  have hr := zero_le_one.trans P.radius_one_le
  have hFamilies := P.completedStateWords hT hAmp
  have hVs (i : ℕ) (hi : i ∈ levels) : ContDiffOn ℝ ∞ (V i) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V i (z,θ)) (2*Real.pi) := ⟨(hFamilies i hi).1,(hFamilies i hi).2.1⟩
  have hc (i j : ℕ) : 0 ≤ wt i j := add_nonneg (P.caps_nonneg i j).1 (mul_nonneg hPeak (P.caps_nonneg i j).2)
  have hSc (j : ℕ) (hj : j ≤ 3) : 0 ≤ Sc j := add_nonneg (hParent j hj) (sum_nonneg fun i _ => hc i j)
  have hSum : 0 ≤ ∑ j ∈ Finset.range 4, Sc j := sum_nonneg fun j hj => hSc j (by have := mem_range.mp hj; omega)
  have hSum' : 0 ≤ ∑ j ∈ Finset.range 3, |Rc j| := sum_nonneg fun j _ => abs_nonneg _
  have hStateK (j : ℕ) (hj : j ≤ 3) : Sc j ≤ HC :=
    (single_le_sum (f := Sc) (fun j hj => hSc j (by have := mem_range.mp hj; omega)) (mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_right hSum')
  have hResK (j : ℕ) (hj : j ≤ 2) : Rc j ≤ HC :=
    (le_abs_self (Rc j)).trans ((single_le_sum (f := fun k => |Rc k|) (fun k _ => abs_nonneg _) (mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left hSum))
  have hMeasured (i : ℕ) (hi : i ∈ levels) (t : I) (j : ℕ) (hj : j ≤ 3) (m : ℕ) :
      MemLp (J (V i) t j m) 2 (profileCylinderMeasure a R) ∧
      lpNorm (J (V i) t j m) 2 (profileCylinderMeasure a R) ≤ wt i j*weight (m+j) P.A P.r ∧
      MemLp (J (V i) t j m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J (V i) t j m) ∞ (profileCylinderMeasure 0 R) ≤ wt i j*weight (m+j) P.A P.r := by
    simpa only [inv_one] using (hFamilies i hi).2.2.1 t j hj m
  have hNmem : N ∈ levels := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hRout (t : I) (j : ℕ) (hj : j ≤ 2) (m : ℕ) :=
    closedSoundProfileResidual_actual_mixedWord_bounds hT P.exponent_nonneg hr hf N old φ normal V t j m C B wt wt wt
      hOld hφ hb hGrad hExact hVs P.coefficients_zero (fun k hk => hCB k (hk.trans hj))
      (fun i _ k _ => ⟨hc i k,hc i k,hc i k⟩)
      (fun k hk l _ x => hOldJet t k (hk.trans hj) l x)
      (fun k hk l _ x => hbJet t k (hk.trans hj) l x)
      (fun i hi k hk l _ x => by
        simpa only [J,profileSlabTimeWordJet,one_smul] using (hFamilies i hi).2.2.2 t k (by omega) l x)
      (fun i hi k hk l _ => hMeasured i hi t k (by omega) l)
      (hMeasured N hNmem t (j+1) (by omega) m)
  have hAt := hRout ⟨0,le_rfl,hT.le⟩ 0 (by decide) 0
  refine ⟨add_nonneg hSum hSum',hAt.1,hAt.2.1,hAt.2.2.1,hAt.2.2.2.1,?_,?_⟩
  · intro t j hj m
    have hState := closedSoundProfileState_mixedWord_le_sum hT hr hf N old φ V t j m (fun i => wt i j) (fun i => wt i j)
      hOld hVs (fun i _ => ⟨hc i j,hc i j⟩)
      (by simpa only [inv_one] using hParentJet t j hj m) (fun i hi => hMeasured i hi t j hj m)
    have hpay := mul_le_mul_of_nonneg_right (hStateK j hj) (by unfold weight; positivity : 0 ≤ weight (m+j) P.A P.r)
    have h := hState.2.2.2
    simpa only [inv_one] using And.intro h.1 (And.intro (h.2.1.trans hpay) (And.intro h.2.2.1 (h.2.2.2.trans hpay)))
  · intro t j hj m
    have h := (hRout t j hj m).2.2.2.2
    have hpay := mul_le_mul_of_nonneg_right (hResK j hj) (by unfold weight; positivity : 0 ≤ weight (m+j+1) P.A P.r)
    exact ⟨h.1,h.2.1.trans hpay,h.2.2.1,h.2.2.2.trans hpay⟩

end ChaplyginBlowup.Acoustic
