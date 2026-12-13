import ChaplyginBlowup.SoundProfileFiniteResidualCoefficientBudget
import ChaplyginBlowup.ProfileCylinderMeasure

/-! The finite phase sum and its measured normalized source share the
same completed profiles, background, phase and physical space weight. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 12000000 in
theorem closedSoundProfileResidual_actual_mixedWord_bounds
    {T A r a R freq : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hr : 0 ≤ r) (hf : 1 ≤ freq)
    (N : ℕ) (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ)
    (b : SpaceTime → Space) (V : ℕ → SoundProfile) (t : Icc (0:ℝ) T) (k m : ℕ)
    (C Hb : ℕ → ℝ) (HV H₂ H₀ : ℕ → ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := transverseLabelAngleAxis
    let K := Finset.Icc 1 N
    let J (F : SoundProfile) (j l : ℕ) := profileSlabTimeWordJet d 1 (profileSoundFibre F) j t l
    let B (H : ℕ → ℕ → ℝ) := (∑ n ∈ Finset.Icc N (2*N), closedProfileResidualCoefficientCost N n k C Hb HV H)*
      weight (m+k+1) A r
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ b S → EqOn b (spatialGradient φ) O →
    EqOn (fun z => soundJetResidual (Z z) (fderivWithin ℝ Z S z)) 0 S →
    (∀ i ∈ K, ContDiffOn ℝ ∞ (V i) Ω ∧ ∀ z ∈ S, Function.Periodic (fun θ => V i (z,θ)) (2*Real.pi)) →
    (∀ n < N, EqOn (soundProfileCoefficient N n Z φ V) 0 (O ×ˢ (univ : Set ℝ))) →
    (∀ j ≤ k, 0 ≤ C j ∧ 0 ≤ Hb j) → (∀ i ∈ K, ∀ j ≤ k, 0 ≤ HV i j ∧ 0 ≤ H₂ i j ∧ 0 ≤ H₀ i j) →
    (∀ j ≤ k, ∀ l ≤ m+1, ∀ x, ‖J (Z ∘ Prod.fst) j l x‖ ≤ C j*weight (l+j) A r) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤ Hb j*weight (l+j) A r) →
    (∀ i ∈ K, ∀ j ≤ k, ∀ l ≤ m, ∀ x, ‖J (V i) j l x‖ ≤ HV i j*weight (l+j) A r) →
    (∀ i ∈ K, ∀ j ≤ k, ∀ l ≤ m+1,
      MemLp (J (V i) j l) 2 (profileCylinderMeasure a R) ∧
      lpNorm (J (V i) j l) 2 (profileCylinderMeasure a R) ≤ H₂ i j*weight (l+j) A r ∧
      MemLp (J (V i) j l) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J (V i) j l) ∞ (profileCylinderMeasure 0 R) ≤ H₀ i j*weight (l+j) A r) →
    (MemLp (J (V N) (k+1) m) 2 (profileCylinderMeasure a R) ∧
      lpNorm (J (V N) (k+1) m) 2 (profileCylinderMeasure a R) ≤ H₂ N (k+1)*weight (m+k+1) A r ∧
      MemLp (J (V N) (k+1) m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J (V N) (k+1) m) ∞ (profileCylinderMeasure 0 R) ≤ H₀ N (k+1)*weight (m+k+1) A r) →
    let U (z : SpaceTime) := Z z+∑ j ∈ K, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let Q := normalizedProfileRemainderWithin S N freq⁻¹ Z φ V
    ContDiffOn ℝ ∞ U S ∧ ContDiffOn ℝ ∞ Q Ω ∧
    (∀ z ∈ S, Function.Periodic (fun θ => Q (z,θ)) (2*Real.pi)) ∧
    EqOn (fun z => freq^N • soundJetResidual (U z) (fderivWithin ℝ U S z)) (Q ∘ phaseGraph freq φ) S ∧
    MemLp (J Q k m) 2 (profileCylinderMeasure a R) ∧ lpNorm (J Q k m) 2 (profileCylinderMeasure a R) ≤ B H₂ ∧
    MemLp (J Q k m) ∞ (profileCylinderMeasure 0 R) ∧ lpNorm (J Q k m) ∞ (profileCylinderMeasure 0 R) ≤ B H₀ := by
  intro S O Ω d K J B hZ hφ hb hGrad hOld hV hCancel hNonneg hVNonneg hZJet hbJet hVJet hVMeasure hTime U Q
  have hf' : freq ≠ 0 := (lt_of_lt_of_le zero_lt_one hf).ne'
  obtain ⟨hU,hQ,hQPer,hEq⟩ := closedSoundProfileResidual_eq_normalized_of_profiles hT N hZ hφ hV hCancel hf'
  have hRead : EqOn (fun z => freq^N • soundJetResidual (U z) (fderivWithin ℝ U S z)) (Q ∘ phaseGraph freq φ) S := by
    intro z hz
    have h := hEq hz
    have hZero : soundJetResidual (Z z) (fderivWithin ℝ Z S z) = 0 := hOld hz
    change soundJetResidual (U z) (fderivWithin ℝ U S z)-soundJetResidual (Z z) (fderivWithin ℝ Z S z) =
      (freq⁻¹)^N • Q (phaseGraph freq φ z) at h
    rw [hZero,sub_zero] at h
    change freq^N • soundJetResidual (U z) (fderivWithin ℝ U S z) = Q (phaseGraph freq φ z)
    rw [h,smul_smul,← mul_pow,mul_inv_cancel₀ hf',one_pow,one_smul]
  have hDφ := closedProfilePhase_spatialPairing hT φ b hφ hb.continuousOn hGrad
  have hBounds {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure (Space × ℝ)} (H : ℕ → ℕ → ℝ)
      (hH : ∀ i ∈ K, ∀ j ≤ k, 0 ≤ H i j)
      (hMeas : ∀ i ∈ K, ∀ j ≤ k, ∀ l ≤ m+1, MemLp (J (V i) j l) p μ ∧
        lpNorm (J (V i) j l) p μ ≤ H i j*weight (l+j) A r)
      (hTimeN : MemLp (J (V N) (k+1) m) p μ ∧
        lpNorm (J (V N) (k+1) m) p μ ≤ H N (k+1)*weight (m+k+1) A r) :
      MemLp (J Q k m) p μ ∧ lpNorm (J Q k m) p μ ≤ B H := by
    have h := normalizedProfileRemainderWithin_mixedWord_le_sum hT hp hf N Z φ V 1 t k m
      (fun n => closedProfileResidualCoefficientCost N n k C Hb HV H*weight (m+k+1) A r)
      (fun n hn => by
        have hNn := (Finset.mem_Icc.mp hn).1
        refine soundProfileCoefficientWithin_high_mixedWord_le_totalWeight hT hA hr hp hNn Z φ b V t k m C Hb HV H
          hZ hb hDφ (fun i hi => (hV i hi).1) hNonneg
          (fun i hi j hj => ⟨(hVNonneg i hi j hj).1,hH i hi j hj⟩) hZJet hbJet hVJet hMeas ?_
        intro i hi
        have hi' := mem_filter.mp hi
        have he : i = N := le_antisymm (Finset.mem_Icc.mp hi'.1).2 (hi'.2.symm ▸ hNn)
        simpa only [he] using hTimeN)
    exact ⟨h.2.1, h.2.2.trans_eq (Finset.sum_mul _ _ _).symm⟩
  have h₂ := hBounds (by norm_num : (1:ℝ≥0∞) ≤ 2) H₂ (fun i hi j hj => (hVNonneg i hi j hj).2.1)
    (fun i hi j hj l hl => ⟨(hVMeasure i hi j hj l hl).1,(hVMeasure i hi j hj l hl).2.1⟩) ⟨hTime.1,hTime.2.1⟩
  have h₀ := hBounds (le_top : (1:ℝ≥0∞) ≤ ⊤) H₀ (fun i hi j hj => (hVNonneg i hi j hj).2.2)
    (fun i hi j hj l hl => (hVMeasure i hi j hj l hl).2.2) hTime.2.2
  exact ⟨hU,hQ,hQPer,hRead,h₂.1,h₂.2,h₀⟩

end ChaplyginBlowup.Acoustic
