import ChaplyginBlowup.SoundProfileAcousticInputSupport

/-! Assemble the three physical contributions before the phase-normal
projection, keeping the same measure and post-differentiation amplitude. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray Angle

theorem closedProfileAcousticInput_mixedWord_le_of_terms
    {T p : ℝ} (hT : 0 < T) {ν : Measure (Space × ℝ)} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (n : ℕ) (Z : SpaceTime → SoundState) (b : SpaceTime → Space) (M : ℕ → SpaceTime → SoundState)
    (U : ℕ → SoundProfile) (κ : SpaceTime × ℝ → Space) (t : Icc (0:ℝ) T) (k m : ℕ)
    (ampInv : ℝ) (bounds : Fin 3 → ℝ) :
    let Λ := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let V (i : ℕ) (w : SpaceTime × ℝ) := M i w.1+U i w
    let G := closedProfileKnownForcing T n b (Function.update V n (U n))
    let C (w : SpaceTime × ℝ) := G w - averageOf p (fun θ => G (w.1,θ))
    let F : Fin 3 → ℝ × (Space × ℝ) → AcousticFibre :=
      ![profileSoundFibre (closedProfileSlowLinearization T Z (U n)), profileSoundFibre C,
        profileSoundFibre (closedProfileAcousticTransverseInput T Z κ)]
    let J (f : ℝ × (Space × ℝ) → AcousticFibre) :=
      profileSlabTimeWordJet transverseLabelAngleAxis ampInv f k t m
    (∀ i, ContDiffOn ℝ ∞ (F i) Λ ∧ MemLp (J (F i)) r ν ∧ lpNorm (J (F i)) r ν ≤ bounds i) →
    let total := profileSoundFibre (closedProfileAcousticInput T p n Z b M U κ)
    ContDiffOn ℝ ∞ total Λ ∧ MemLp (J total) r ν ∧ lpNorm (J total) r ν ≤ ∑ i, bounds i := by
  intro Λ V G C F J hTerms total
  have hEq : (fun z => ∑ i : Fin 3, F i z) = total := by
    funext z
    rw [Fin.sum_univ_three]
    let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
    change soundFibreEquiv (closedProfileSlowLinearization T Z (U n) w) + soundFibreEquiv (C w) +
      soundFibreEquiv (closedProfileAcousticTransverseInput T Z κ w) = soundFibreEquiv
        ((closedProfileSlowLinearization T Z (U n) w + C w)+closedProfileAcousticTransverseInput T Z κ w)
    rw [map_add,map_add]
  have hJets : J total = ∑ i : Fin 3, J (F i) := by
    have h := profileSlabTimeWordJet_fun_sum hT (univ : Finset (Fin 3)) transverseLabelAngleAxis ampInv F
      (fun i _ => (hTerms i).1) k t m
    rw [hEq] at h
    exact h
  have hMem (i : Fin 3) (_ : i ∈ (univ : Finset (Fin 3))) : MemLp (J (F i)) r ν := (hTerms i).2.1
  refine ⟨by rw [← hEq]; exact ContDiffOn.sum (fun i _ => (hTerms i).1),?_⟩
  rw [hJets]
  exact ⟨memLp_finsetSum' _ hMem,(lpNorm_sum_le hMem hr).trans
    (Finset.sum_le_sum fun i _ => (hTerms i).2.2)⟩

end ChaplyginBlowup.Acoustic
