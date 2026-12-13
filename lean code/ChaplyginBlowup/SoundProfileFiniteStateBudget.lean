import ChaplyginBlowup.SoundProfileCompletedMixedBounds

/-! The state entering the phase graph keeps the full initial background
perturbation and the same completed finite family at every frequency. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 6500000 in
theorem closedSoundProfileState_mixedWord_le_sum
    {T A r a R freq M₂ M₀ : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hf : 1 ≤ freq)
    (N : ℕ) (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile)
    (t : Icc (0:ℝ) T) (k m : ℕ) (H₂ H₀ : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let K := Finset.Icc 1 N
    let M (z : SpaceTime) := Z z-((0,1):SoundState)
    let W (z : SpaceTime × ℝ) := ∑ i ∈ K, (freq⁻¹)^i • V i z
    let P (z : SpaceTime × ℝ) := M z.1+W z
    let J (F : SoundProfile) := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre F) k t m
    let wgt := weight (m+k) A r
    ContDiffOn ℝ ∞ Z S →
    (∀ i ∈ K, ContDiffOn ℝ ∞ (V i) Ω ∧ ∀ z ∈ S, Function.Periodic (fun θ => V i (z,θ)) (2*Real.pi)) →
    (∀ i ∈ K, 0 ≤ H₂ i ∧ 0 ≤ H₀ i) →
    (MemLp (J (M ∘ Prod.fst)) 2 (profileCylinderMeasure a R) ∧
      lpNorm (J (M ∘ Prod.fst)) 2 (profileCylinderMeasure a R) ≤ M₂*wgt ∧
      MemLp (J (M ∘ Prod.fst)) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J (M ∘ Prod.fst)) ∞ (profileCylinderMeasure 0 R) ≤ M₀*wgt) →
    (∀ i ∈ K, MemLp (J (V i)) 2 (profileCylinderMeasure a R) ∧ lpNorm (J (V i)) 2 (profileCylinderMeasure a R) ≤ H₂ i*wgt ∧
      MemLp (J (V i)) ∞ (profileCylinderMeasure 0 R) ∧ lpNorm (J (V i)) ∞ (profileCylinderMeasure 0 R) ≤ H₀ i*wgt) →
    ContDiffOn ℝ ∞ P Ω ∧ (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) (2*Real.pi)) ∧
    (∀ z, P (phaseGraph freq φ z) =
      (Z z+∑ i ∈ K, (freq⁻¹)^i • V i (phaseGraph freq φ z))-((0,1):SoundState)) ∧
    MemLp (J P) 2 (profileCylinderMeasure a R) ∧ lpNorm (J P) 2 (profileCylinderMeasure a R) ≤ (M₂+∑ i ∈ K,H₂ i)*wgt ∧
    MemLp (J P) ∞ (profileCylinderMeasure 0 R) ∧ lpNorm (J P) ∞ (profileCylinderMeasure 0 R) ≤ (M₀+∑ i ∈ K,H₀ i)*wgt := by
  intro S Ω K M W P J wgt hZ hV hH hM hProfile
  let c (i : ℕ) := (freq⁻¹)^i
  let G (i : ℕ) (z : ℝ × (Space × ℝ)) := c i • profileSoundFibre (V i) z
  have hM' : ContDiffOn ℝ ∞ M S := hZ.sub contDiffOn_const
  have hW : ContDiffOn ℝ ∞ W Ω := ContDiffOn.sum (fun i hi => ((hV i hi).1).const_smul _)
  have hpW (z : SpaceTime) (hz : z ∈ S) : Function.Periodic (fun θ => W (z,θ)) (2*Real.pi) := by
    intro θ
    change (∑ i ∈ K, c i • V i (z,θ+2*Real.pi)) = ∑ i ∈ K, c i • V i (z,θ)
    exact sum_congr rfl (fun i hi => congrArg (c i • ·) ((hV i hi).2 z hz θ))
  have hEq : profileSoundFibre W = fun z => ∑ i ∈ K, G i z := by
    funext z
    change soundFibreEquiv (∑ i ∈ K, c i • V i ((z.1,z.2.1),z.2.2)) = _
    rw [map_sum]
    exact sum_congr rfl fun i _ => soundFibreEquiv.map_smul _ _
  have hc (i : ℕ) : 0 ≤ c i ∧ c i ≤ 1 :=
    ⟨pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hf)) _,
      pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hf)) (inv_le_one_of_one_le₀ hf)⟩
  have hSum {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure (Space × ℝ)} (H : ℕ → ℝ)
      (hProfile : ∀ i ∈ K, MemLp (J (V i)) p μ ∧ lpNorm (J (V i)) p μ ≤ H i*wgt) :
      MemLp (J W) p μ ∧ lpNorm (J W) p μ ≤ (∑ i ∈ K,H i)*wgt := by
    have h := profileSlabTimeWordJet_sum_bounds hT (ν := μ) hp K G (fun i => H i*wgt) 1 t k m (fun i hi => by
      have hs := profileSoundFibre_contDiffOn (hV i hi).1
      refine ⟨hs.const_smul _,?_⟩
      have hJet := profileSlabTimeWordJet_const_smul_closed hT hs (c i) 1 t k m
      change profileSlabTimeWordJet transverseLabelAngleAxis 1 (G i) k t m = c i • J (V i) at hJet
      change MemLp (profileSlabTimeWordJet transverseLabelAngleAxis 1 (G i) k t m) p μ ∧
        lpNorm (profileSlabTimeWordJet transverseLabelAngleAxis 1 (G i) k t m) p μ ≤ H i*wgt
      rw [hJet]
      refine ⟨(hProfile i hi).1.const_smul _,?_⟩
      rw [lpNorm_const_smul]
      change ‖c i‖*lpNorm (J (V i)) p μ ≤ _
      rw [Real.norm_of_nonneg (hc i).1]
      exact (mul_le_of_le_one_left lpNorm_nonneg (hc i).2).trans (hProfile i hi).2)
    change MemLp (profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre W) k t m) p μ ∧
      lpNorm (profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre W) k t m) p μ ≤ _
    rw [hEq,Finset.sum_mul]
    exact h.2
  have h₂ := hSum (by norm_num : (1:ℝ≥0∞) ≤ 2) H₂ (fun i hi => ⟨(hProfile i hi).1,(hProfile i hi).2.1⟩)
  have h₀ := hSum (le_top : (1:ℝ≥0∞) ≤ ⊤) H₀ (fun i hi => (hProfile i hi).2.2)
  have hh := profile_completed_mixedNorms_le_of_split (amp := 1) (peak := 1) (a := a) (R := R) (A := A)
    hT zero_lt_one le_rfl hr
    (sum_nonneg fun i hi => (hH i hi).1) (sum_nonneg fun i hi => (hH i hi).2) M W t k m hM' hW hpW hM
    (by simpa only [inv_one] using And.intro h₂.1 (And.intro h₂.2 h₀))
  refine ⟨hh.1,hh.2.1,?_,hh.2.2.1,?_,hh.2.2.2.2.1,?_⟩
  · intro z
    change Z z-((0,1):SoundState)+W (phaseGraph freq φ z) = _
    change Z z-((0,1):SoundState)+W (phaseGraph freq φ z) = Z z+W (phaseGraph freq φ z)-((0,1):SoundState)
    abel
  · simpa only [one_mul] using hh.2.2.2.1
  · simpa only [one_mul] using hh.2.2.2.2.2.1

end ChaplyginBlowup.Acoustic
