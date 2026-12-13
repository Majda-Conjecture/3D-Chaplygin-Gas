import ChaplyginBlowup.SoundProfileCompletedMixedBounds

/-! The oscillatory part after the transverse solve uses the same
post-differentiation normalization on both summands. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

theorem memLp_soundProfile_mixedWord_add_le {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ν : Measure (Space × ℝ)}
    (U K : SoundProfile) (t : Icc (0:ℝ) T) (j m : ℕ) (q : ℝ) {HU HK : ℝ} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let F (P : SoundProfile) := profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre P) j t m
    ContDiffOn ℝ ∞ U Ω → ContDiffOn ℝ ∞ K Ω →
    MemLp (F U) p ν → lpNorm (F U) p ν ≤ HU →
    MemLp (F K) p ν → lpNorm (F K) p ν ≤ HK →
    MemLp (F (U+K)) p ν ∧ lpNorm (F (U+K)) p ν ≤ HU+HK := by
  intro S Ω F hU hK hU₂ hUb hK₂ hKb
  let C : Fin 2 → ℝ × (Space × ℝ) → AcousticFibre := ![profileSoundFibre U,profileSoundFibre K]
  have hC (i : Fin 2) : ContDiffOn ℝ ∞ (C i) (Icc 0 T ×ˢ (univ : Set (Space × ℝ))) := by
    fin_cases i
    · exact profileSoundFibre_contDiffOn hU
    · exact profileSoundFibre_contDiffOn hK
  have hRead : profileSoundFibre (U+K) = fun z => ∑ i : Fin 2, C i z := by
    funext z
    rw [Fin.sum_univ_two]
    exact soundFibreEquiv.map_add _ _
  have hSum : F (U+K) = F U+F K := by
    change profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre (U+K)) j t m = _
    rw [hRead,profileSlabTimeWordJet_fun_sum hT Finset.univ transverseLabelAngleAxis q C (fun i _ => hC i) j t m,
      Fin.sum_univ_two]
    rfl
  rw [hSum]
  exact ⟨hU₂.add hK₂,(lpNorm_add_le hU₂ hp).trans (add_le_add hUb hKb)⟩

end ChaplyginBlowup.Acoustic
