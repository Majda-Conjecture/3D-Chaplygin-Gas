import ChaplyginBlowup.SoundProfileMeanConjugatedForce
import ChaplyginBlowup.PhysicalOrderedWordSliceSobolev

/-! Supply both norms of the actual conjugated mean source at one closed
time. The pointwise estimate uses two further spatial derivatives only. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray Angle DerivativeWeight

set_option maxHeartbeats 6500000 in
theorem exists_closedMeanSource_conjugatedMixedL2Sup_of_integrand :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ {T p a R A r C : ℝ},
    0 < T → 0 < p → |a| ≤ (3:ℝ)/2 → 1 ≤ R → 0 ≤ A → 1 ≤ r → 0 ≤ C →
    ∀ {n : ℕ}, 1 ≤ n → ∀ (b : SpaceTime → Space) (V : ℕ → SoundProfile) (G : SpaceTime → SoundState)
      (k l o mCap : ℕ), l ≤ mCap → ∀ (t : Icc (0:ℝ) T),
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let χ := conjugatingWeight a R
    let μ := densityMeasure (fun x => (χ x)^2)
    let F := profileSoundFibre (meanProfileIntegrandWithin S n b V)
    let ν : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
    let W (j : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1 F k t j
    let g (z : SpaceTime) := χ z.2 • soundFibreEquiv (G z)
    let J (x : Space) := orderedWordJet axis (profileSlabTimeSlice T g k t) x l
    let cap := max 1 ((Real.sqrt 3)^mCap*Cs)*(3*C*weight (l+2+k+o) (max A 33) r)
    ContDiffOn ℝ ∞ G S → ContDiffOn ℝ ∞ b S →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) (S ×ˢ univ)) →
    EqOn G (fun z => -averageOf p (fun θ => profileKnownForce n (b z) V (z,θ)+
      (inner ℝ (b z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O →
    (∀ j ≤ l+2, MemLp (W j) 2 (μ.prod ν) ∧ lpNorm (W j) 2 (μ.prod ν) ≤ C*weight (j+k+o) A r) →
    MemLp J 2 volume ∧ lpNorm J 2 volume ≤ cap ∧ ∀ x, ‖J x‖ ≤ cap := by
  obtain ⟨Cs,hCs,hSup⟩ := exists_norm_orderedWordJet_le_of_sliceL2 (E := AcousticFibre)
  refine ⟨Cs,hCs,?_⟩
  intro T p a R A r C hT hp ha hR hA hr hC n hn b V G k l o mCap hm t S O χ μ F ν W g J cap hG hb hV hSource hW
  have hA' : 0 ≤ max A 33 := hA.trans (le_max_left _ _)
  have hC' : 0 ≤ 3*C := by positivity
  have hg : ContDiffOn ℝ ∞ g S :=
    (((conjugatingWeight_contDiff a R).comp contDiff_snd).contDiffOn.smul
      (soundFibreEquiv.contDiff.comp_contDiffOn hG))
  let u := profileSlabTimeSlice T g k t
  have hu : ContDiff ℝ ∞ u := profileSlabTimeSlice_contDiff hT hg k t
  have hJet (j : ℕ) (hj : j ≤ l+2) :
      let D (x : Space) := orderedWordJet axis u x j
      MemLp D 2 volume ∧ lpNorm D 2 volume ≤ 3*C*weight (j+(k+o)) (max A 33) r := by
    have h := closedMeanSource_conjugatedMixedL2_of_integrand hT hp ha hR hA hr hC hn
      (b := b) (V := V) (G := G) k j o t hG hb hV hSource (fun i hi => hW i (hi.trans hj))
    simpa only [Nat.add_assoc] using h
  obtain ⟨hMem,hNorm⟩ := hJet l (by omega)
  have hWeight : 0 ≤ weight (l+2+k+o) (max A 33) r := by unfold weight; positivity
  have hMult : 0 ≤ 3*C*weight (l+2+k+o) (max A 33) r := mul_nonneg hC' hWeight
  refine ⟨hMem,hNorm.trans ?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left (weight_mono_order hA' hr
      (show l+(k+o) ≤ l+2+k+o by omega)) hC').trans
    exact le_mul_of_one_le_left hMult (le_max_left _ _)
  · intro x
    have hTop := hSup hA' hr hC' l (k+o) u hu hJet x
    have hS : 1 ≤ Real.sqrt (3:ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    refine hTop.trans ?_
    rw [show l+2+(k+o) = l+2+k+o by omega]
    calc
      _ = ((Real.sqrt 3)^l*Cs)*(3*C*weight (l+2+k+o) (max A 33) r) := by ring
      _ ≤ cap := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hS hm) hCs.le).trans (le_max_right _ _)) hMult

end ChaplyginBlowup.Acoustic
