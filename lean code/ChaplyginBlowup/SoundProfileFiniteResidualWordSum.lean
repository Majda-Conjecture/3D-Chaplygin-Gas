import ChaplyginBlowup.SoundProfileClosedResidual
import ChaplyginBlowup.SoundProfileSpatialProductMixedWeight

/-! Sum the actual finite profile coefficients in the same closed time
slice. For frequencies at least one, each surviving scalar factor costs
at most one, independently of the chosen frequency. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

theorem profileSlabTimeWordJet_congr_closed {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : ℝ × (Space × ℝ) → E}
    (hEq : EqOn F G (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))))
    (q : ℝ) (t : Icc (0:ℝ) T) (k m : ℕ) :
    profileSlabTimeWordJet transverseLabelAngleAxis q F k t m =
      profileSlabTimeWordJet transverseLabelAngleAxis q G k t m := by
  have he : profileSlabTimeSlice T F k t = profileSlabTimeSlice T G k t := by
    funext y
    exact iteratedDerivWithin_congr (fun z hz => hEq (show (z,y) ∈ _ from ⟨hz,mem_univ _⟩)) t.property
  change (fun x => q • orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T F k t) x m) =
    fun x => q • orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T G k t) x m
  rw [he]

theorem profileSlabTimeWordJet_const_smul_closed {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × (Space × ℝ) → E}
    (hF : ContDiffOn ℝ ∞ F (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))))
    (c q : ℝ) (t : Icc (0:ℝ) T) (k m : ℕ) :
    profileSlabTimeWordJet transverseLabelAngleAxis q (fun z => c • F z) k t m =
      c • profileSlabTimeWordJet transverseLabelAngleAxis q F k t m := by
  let L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have hSlice := profileSlabTimeSlice_map hT L hF k t
  change (fun x => q • orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (L ∘ F) k t) x m) = _
  rw [hSlice]
  have hSmooth := profileSlabTimeSlice_contDiff hT hF k t
  have hWord : ∀ l x, orderedDerivative l (L ∘ profileSlabTimeSlice T F k t) x =
      L (orderedDerivative l (profileSlabTimeSlice T F k t) x) := fun l x =>
    orderedDerivative_map isOpen_univ l L hSmooth.contDiffOn (mem_univ x)
  funext x
  apply PiLp.ext
  intro u
  change q • orderedDerivative (List.ofFn (transverseLabelAngleAxis ∘ u)) (L ∘ profileSlabTimeSlice T F k t) x =
    c • (q • orderedDerivative (List.ofFn (transverseLabelAngleAxis ∘ u)) (profileSlabTimeSlice T F k t) x)
  rw [hWord]
  exact smul_comm q c (orderedDerivative (List.ofFn (transverseLabelAngleAxis ∘ u)) (profileSlabTimeSlice T F k t) x)

theorem profileSlabTimeWordJet_sum_bounds {T : ℝ} (hT : 0 < T) {J : Type*}
    {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset J)
    (F : J → ℝ × (Space × ℝ) → AcousticFibre) (Cf : J → ℝ)
    (q : ℝ) (t : Icc (0:ℝ) T) (k m : ℕ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let D (G : ℝ × (Space × ℝ) → AcousticFibre) := profileSlabTimeWordJet transverseLabelAngleAxis q G k t m
    (∀ i ∈ s, ContDiffOn ℝ ∞ (F i) S ∧ MemLp (D (F i)) p ν ∧ lpNorm (D (F i)) p ν ≤ Cf i) →
    let total (z : ℝ × (Space × ℝ)) := ∑ i ∈ s, F i z
    ContDiffOn ℝ ∞ total S ∧ MemLp (D total) p ν ∧ lpNorm (D total) p ν ≤ ∑ i ∈ s, Cf i := by
  intro S D h total
  refine ⟨ContDiffOn.sum (fun i hi => (h i hi).1),?_⟩
  have he : D total = ∑ i ∈ s, D (F i) :=
    profileSlabTimeWordJet_fun_sum hT s transverseLabelAngleAxis q F (fun i hi => (h i hi).1) k t m
  have hMem (i : J) (hi : i ∈ s) : MemLp (D (F i)) p ν := (h i hi).2.1
  rw [he]
  exact ⟨memLp_finsetSum' _ hMem,(lpNorm_sum_le hMem hp).trans (Finset.sum_le_sum fun i hi => (h i hi).2.2)⟩

theorem normalizedProfileRemainderWithin_mixedWord_le_sum {T : ℝ} (hT : 0 < T)
    {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p) {freq : ℝ} (hf : 1 ≤ freq)
    (N : ℕ) (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile)
    (q : ℝ) (t : Icc (0:ℝ) T) (k m : ℕ) (B : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Λ := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let D (G : SoundProfile) := profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre G) k t m
    (∀ n ∈ Finset.Icc N (2*N), let F := soundProfileCoefficientWithin S N n Z φ V
      ContDiffOn ℝ ∞ (profileSoundFibre F) Λ ∧ MemLp (D F) p ν ∧ lpNorm (D F) p ν ≤ B n) →
    let F := normalizedProfileRemainderWithin S N freq⁻¹ Z φ V
    ContDiffOn ℝ ∞ (profileSoundFibre F) Λ ∧ MemLp (D F) p ν ∧ lpNorm (D F) p ν ≤ ∑ n ∈ Finset.Icc N (2*N), B n := by
  intro S Λ D h F
  let s := Finset.Icc N (2*N)
  let c (n : ℕ) := (freq⁻¹)^(n-N)
  let G (n : ℕ) := profileSoundFibre (soundProfileCoefficientWithin S N n Z φ V)
  let J (n : ℕ) (z : ℝ × (Space × ℝ)) := c n • G n z
  have hf₀ : 0 ≤ freq⁻¹ := inv_nonneg.mpr (zero_le_one.trans hf)
  have hf₁ : freq⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf
  have hC (n : ℕ) : 0 ≤ c n ∧ c n ≤ 1 := ⟨pow_nonneg hf₀ _,pow_le_one₀ hf₀ hf₁⟩
  have hEq : profileSoundFibre F = fun z => ∑ n ∈ s, J n z := by
    funext z
    let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
    change soundFibreEquiv (∑ n ∈ s, c n • soundProfileCoefficientWithin S N n Z φ V w) = _
    rw [map_sum]
    apply sum_congr rfl
    intro n _
    exact soundFibreEquiv.map_smul _ _
  have hJ (n : ℕ) (hn : n ∈ s) :
      ContDiffOn ℝ ∞ (J n) Λ ∧ MemLp (profileSlabTimeWordJet transverseLabelAngleAxis q (J n) k t m) p ν ∧
      lpNorm (profileSlabTimeWordJet transverseLabelAngleAxis q (J n) k t m) p ν ≤ B n := by
    obtain ⟨hs,hm,hb⟩ := h n hn
    have he := profileSlabTimeWordJet_const_smul_closed hT hs (c n) q t k m
    change profileSlabTimeWordJet transverseLabelAngleAxis q (J n) k t m =
      c n • D (soundProfileCoefficientWithin S N n Z φ V) at he
    refine ⟨hs.const_smul _,?_⟩
    rw [he]
    refine ⟨hm.const_smul _,?_⟩
    rw [lpNorm_const_smul]
    change ‖c n‖ * lpNorm (D (soundProfileCoefficientWithin S N n Z φ V)) p ν ≤ B n
    rw [Real.norm_eq_abs,abs_of_nonneg (hC n).1]
    exact (mul_le_of_le_one_left lpNorm_nonneg (hC n).2).trans hb
  change ContDiffOn ℝ ∞ (profileSoundFibre F) Λ ∧
    MemLp (profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre F) k t m) p ν ∧
    lpNorm (profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre F) k t m) p ν ≤ _
  rw [hEq]
  exact profileSlabTimeWordJet_sum_bounds hT hp s J B q t k m hJ

end ChaplyginBlowup.Acoustic
