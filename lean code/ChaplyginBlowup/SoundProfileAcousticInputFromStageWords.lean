import ChaplyginBlowup.SoundProfileCenteredKnownForceFromEarlier
import ChaplyginBlowup.SoundProfileAcousticInputBudget
import ChaplyginBlowup.SoundProfileAcousticSlowBudget

/-! The three acoustic contributions of the current step, in the same
two physical norms and on the same closed time slice. Only the slow
linearization of the incoming longitudinal profile uses the next time
slot. The transverse contribution uses spatial derivatives. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray Angle DerivativeWeight

/-- Cost of the three terms before applying the phase projection. -/
def acousticInputStageWordCost (n k : ℕ) (Cz B : ℕ → ℝ) (C D H : ℕ → ℕ → ℝ)
    (Hp Hκ : ℕ → ℝ) : ℝ :=
  (Hp (k+1)+36*(∑ j ∈ range (k+1), Cz j*Hp (k-j)))+
    centeredEarlierProfileCost n k B C D H+
    54*(∑ j ∈ range (k+1), Cz j*Hκ (k-j))

set_option maxHeartbeats 17000000 in
theorem closedProfileAcousticInput_mixedWord_le_of_stageWords
    {T a r w R : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (Z : SpaceTime → SoundState) (b : SpaceTime → Space) (M : ℕ → SpaceTime → SoundState)
    (U : ℕ → SoundProfile) (κ : SpaceTime × ℝ → Space)
    (t : Icc (0:ℝ) T) (m k : ℕ) (q : ℝ)
    (Cz B : ℕ → ℝ) (C D H₂ H₀ : ℕ → ℕ → ℝ) (P₂ P₀ K₂ K₀ : ℕ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Λ := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let p := 2*Real.pi
    let I := Finset.Icc 1 (n-1)
    let d := transverseLabelAngleAxis
    let V (i : ℕ) (x : SpaceTime × ℝ) := M i x.1+U i x
    let J (f : SoundProfile) (j : ℕ) (l : ℕ) := profileSlabTimeWordJet d q (profileSoundFibre f) j t l
    let Jκ (j : ℕ) (l : ℕ) := profileSlabTimeWordJet d q (fun x => κ ((x.1,x.2.1),x.2.2)) j t l
    let μ₂ := profileCylinderMeasure w R
    let μ₀ := profileCylinderMeasure 0 R
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ (U n) Ω → ContDiffOn ℝ ∞ κ Ω →
    (∀ i ∈ I, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    (∀ j ≤ k, 0 ≤ Cz j ∧ 0 ≤ B j ∧ 0 ≤ P₂ j ∧ 0 ≤ P₀ j ∧ 0 ≤ K₂ j ∧ 0 ≤ K₀ j) →
    (∀ i ∈ I, ∀ j ≤ k, 0 ≤ C i j ∧ 0 ≤ D i j ∧ 0 ≤ H₂ i j ∧ 0 ≤ H₀ i j) →
    (∀ j ≤ k, ∀ l ≤ m+1, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (Z ∘ Prod.fst)) j t) x l‖ ≤ Cz j*weight (l+j) a r) →
    (∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤ B j*weight (l+j) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m+1, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (V i)) j t) x l‖ ≤ C i j*weight (l+j) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x l‖ ≤ D i j*weight (l+j) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m+1,
      MemLp (J (U i) j l) 2 μ₂ ∧ lpNorm (J (U i) j l) 2 μ₂ ≤ H₂ i j*weight (l+j) a r ∧
      MemLp (J (U i) j l) ∞ μ₀ ∧ lpNorm (J (U i) j l) ∞ μ₀ ≤ H₀ i j*weight (l+j) a r) →
    (∀ j ≤ k, ∀ l ≤ m+1,
      MemLp (J (U n) j l) 2 μ₂ ∧ lpNorm (J (U n) j l) 2 μ₂ ≤ P₂ j*weight (l+j) a r ∧
      MemLp (J (U n) j l) ∞ μ₀ ∧ lpNorm (J (U n) j l) ∞ μ₀ ≤ P₀ j*weight (l+j) a r) →
    (MemLp (J (U n) (k+1) m) 2 μ₂ ∧ lpNorm (J (U n) (k+1) m) 2 μ₂ ≤ P₂ (k+1)*weight (m+(k+1)) a r ∧
      MemLp (J (U n) (k+1) m) ∞ μ₀ ∧ lpNorm (J (U n) (k+1) m) ∞ μ₀ ≤ P₀ (k+1)*weight (m+(k+1)) a r) →
    (∀ j ≤ k, ∀ l ≤ m+1,
      MemLp (Jκ j l) 2 μ₂ ∧ lpNorm (Jκ j l) 2 μ₂ ≤ K₂ j*weight (l+j) a r ∧
      MemLp (Jκ j l) ∞ μ₀ ∧ lpNorm (Jκ j l) ∞ μ₀ ≤ K₀ j*weight (l+j) a r) →
    let A := closedProfileAcousticInput T p n Z b M U κ
    ContDiffOn ℝ ∞ (profileSoundFibre A) Λ ∧
    MemLp (J A k m) 2 μ₂ ∧ lpNorm (J A k m) 2 μ₂ ≤ acousticInputStageWordCost n k Cz B C D H₂ P₂ K₂*weight (m+k+1) a r ∧
    MemLp (J A k m) ∞ μ₀ ∧ lpNorm (J A k m) ∞ μ₀ ≤ acousticInputStageWordCost n k Cz B C D H₀ P₀ K₀*weight (m+k+1) a r := by
  intro S Ω Λ p I d V J Jκ μ₂ μ₀ hZ hb hP hκ hEarlier hCaps hOldCaps hZWords hbWords hVWords hMWords
    hEarlierWords hPWords hPtime hκWords A
  let G := closedProfileKnownForcing T n b (Function.update V n (U n))
  let G₀ (z : SpaceTime × ℝ) := G z-averageOf p (fun θ => G (z.1,θ))
  let W := weight (m+k+1) a r
  obtain ⟨hG,hG₂,hCG₂,hG₀,hCG₀⟩ := centeredKnownForcing_mixedWord_le_of_earlierProfiles hT hn ha hr b M U
    t m k q B C D H₂ H₀ hb hEarlier (fun j hj => (hCaps j hj).2.1) hOldCaps hbWords hVWords hMWords hEarlierWords
  have hSlow : ContDiffOn ℝ ∞ (profileSoundFibre (closedProfileSlowLinearization T Z (U n))) Λ :=
    profileSoundFibre_contDiffOn (closedProfileSlowLinearization_contDiffOn hT Z (U n) hZ hP)
  have hBoth {u : ℝ≥0∞} (hu : 1 ≤ u) {μ : Measure (Space × ℝ)}
      (H : ℕ → ℕ → ℝ) (Hp Hκ : ℕ → ℝ)
      (hnonneg : ∀ j ≤ k, 0 ≤ Hp j ∧ 0 ≤ Hκ j)
      (hPj : ∀ j ≤ k, ∀ l ≤ m+1,
        MemLp (J (U n) j l) u μ ∧ lpNorm (J (U n) j l) u μ ≤ Hp j*weight (l+j) a r)
      (hPt : MemLp (J (U n) (k+1) m) u μ ∧
        lpNorm (J (U n) (k+1) m) u μ ≤ Hp (k+1)*weight (m+(k+1)) a r)
      (hKj : ∀ j ≤ k, ∀ l ≤ m+1,
        MemLp (Jκ j l) u μ ∧ lpNorm (Jκ j l) u μ ≤ Hκ j*weight (l+j) a r)
      (hCj : MemLp (J G₀ k m) u μ ∧ lpNorm (J G₀ k m) u μ ≤ centeredEarlierProfileCost n k B C D H*W) :
      ContDiffOn ℝ ∞ (profileSoundFibre A) Λ ∧
      MemLp (J A k m) u μ ∧ lpNorm (J A k m) u μ ≤ acousticInputStageWordCost n k Cz B C D H Hp Hκ*W := by
    let X := Hp (k+1)+36*(∑ j ∈ range (k+1), Cz j*Hp (k-j))
    let Y := centeredEarlierProfileCost n k B C D H
    let K := 54*(∑ j ∈ range (k+1), Cz j*Hκ (k-j))
    have hL := closedProfileSlowLinearization_mixedWord_le_totalWeight hT hu Z (U n) t m k 0 q ha hr Cz Hp
      hZ hP (fun j hj => (hCaps j hj).1) (fun j hj => (hnonneg j hj).1) hZWords
      (fun j hj l hl => by simpa only [Nat.add_zero] using hPj j hj l hl)
      (by simpa only [Nat.add_zero] using hPt)
    have hKL := closedProfileAcousticTransverseInput_mixedWord_le_totalWeight hT hu Z κ t m k 0 q ha hr Cz Hκ
      hZ hκ (fun j hj => (hCaps j hj).1) (fun j hj => (hnonneg j hj).2) hZWords
      (fun j hj l hl => by simpa only [Nat.add_zero] using hKj j hj l hl)
    have h := closedProfileAcousticInput_mixedWord_le_of_terms (p := p) hT hu n Z b M U κ t k m q ![X*W,Y*W,K*W] (by
      intro i
      fin_cases i
      · refine ⟨hSlow,hL.1,?_⟩
        change lpNorm (J (closedProfileSlowLinearization T Z (U n)) k m) u μ ≤ X*W
        simpa only [Nat.add_zero,X,W] using hL.2
      · exact ⟨profileSoundFibre_contDiffOn hG,hCj⟩
      · refine ⟨hKL.1,hKL.2.1,?_⟩
        change lpNorm (J (closedProfileAcousticTransverseInput T Z κ) k m) u μ ≤ K*W
        simpa only [Nat.add_zero,K,W] using hKL.2.2)
    refine ⟨h.1,h.2.1,h.2.2.trans_eq ?_⟩
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    change X*W+Y*W+K*W = (X+Y+K)*W
    ring
  have h₂ := hBoth (by norm_num : (1:ℝ≥0∞) ≤ 2) H₂ P₂ K₂
    (fun j hj => ⟨(hCaps j hj).2.2.1,(hCaps j hj).2.2.2.2.1⟩)
    (fun j hj l hl => ⟨(hPWords j hj l hl).1,(hPWords j hj l hl).2.1⟩) ⟨hPtime.1,hPtime.2.1⟩
    (fun j hj l hl => ⟨(hκWords j hj l hl).1,(hκWords j hj l hl).2.1⟩) ⟨hG₂,hCG₂⟩
  have h₀ := hBoth (le_top : (1:ℝ≥0∞) ≤ ⊤) H₀ P₀ K₀
    (fun j hj => ⟨(hCaps j hj).2.2.2.1,(hCaps j hj).2.2.2.2.2⟩)
    (fun j hj l hl => (hPWords j hj l hl).2.2) hPtime.2.2
    (fun j hj l hl => (hκWords j hj l hl).2.2) ⟨hG₀,hCG₀⟩
  exact ⟨h₂.1,h₂.2.1,h₂.2.2,h₀.2⟩

end ChaplyginBlowup.Acoustic
