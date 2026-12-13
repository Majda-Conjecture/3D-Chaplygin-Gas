import ChaplyginBlowup.SoundProfileTransverseSpatialBudget
import ChaplyginBlowup.SoundProfileTransverseOscillatorySource

/-! Read the centered oscillatory bounds in the spatial forcing of the
same transverse equation, on the closed physical cylinder. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

set_option maxHeartbeats 6000000 in
/-- Here the mean and oscillatory profiles are the two parts of the
original family used in `meanProfileIntegrandWithin`. The source itself
continues to use the original products and their angular average. -/
theorem profile_transverseSpatialInput_mixedWord_le_of_oscillatoryIntegrand
    {T a R : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    (v b : SpaceTime → Space) (c : SpaceTime → ℝ) (ell σ : SpaceTime × ℝ → ℝ)
    (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile)
    (t : Icc (0:ℝ) T) (j m : ℕ) (q X₂ P₂ C₂ X₀ P₀ C₀ : ℝ) :
    let p := 2*Real.pi
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let S' := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
    let G := meanProfileIntegrandWithin S n b V
    let H := profileOscillatoryIntegrand T n b M U
    let w (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
    let X (z : ℝ × (Space × ℝ)) := ell (w z) • velocitySkew v (w z).1 (b (w z).1)
    let P (z : ℝ × (Space × ℝ)) := gradient (fun y => c (z.1,y)*σ ((z.1,y),z.2.2)) z.2.1
    let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v b c ell σ G (w z)
    let μ := profileCylinderMeasure a R
    let μ₀ := profileCylinderMeasure 0 R
    let J := fun u => profileSlabTimeWordJet transverseLabelAngleAxis q u j t m
    let JH := profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre H) j t m
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ c S →
    ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ σ Ω →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    ContDiffOn ℝ ∞ (profileSoundFibre H) S' →
    MemLp JH 2 μ → lpNorm JH 2 μ ≤ C₂ → MemLp JH ∞ μ₀ → lpNorm JH ∞ μ₀ ≤ C₀ →
    MemLp (J X) 2 μ → lpNorm (J X) 2 μ ≤ X₂ → MemLp (J P) 2 μ → lpNorm (J P) 2 μ ≤ P₂ →
    MemLp (J X) ∞ μ₀ → lpNorm (J X) ∞ μ₀ ≤ X₀ → MemLp (J P) ∞ μ₀ → lpNorm (J P) ∞ μ₀ ≤ P₀ →
    ContDiffOn ℝ ∞ F S' ∧ MemLp (J F) 2 μ ∧ lpNorm (J F) 2 μ ≤ X₂+P₂+2*C₂ ∧
      MemLp (J F) ∞ μ₀ ∧ lpNorm (J F) ∞ μ₀ ≤ X₀+P₀+2*C₀ := by
  intro p S Ω S' V G H w X P F μ μ₀ J JH hv hb hc hell hσ hU hFibre hCLp hC₂ hCLp₀ hC₀
    hX₂ hX₂cap hP₂ hP₂cap hX₀ hX₀cap hP₀ hP₀cap
  have hp : 0 < p := by dsimp only [p]; positivity
  have hV (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (V i) Ω :=
    ((hU i hi).1.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).add (hU i hi).2
  have hG : ContDiffOn ℝ ∞ G Ω :=
    meanProfileIntegrandWithin_contDiffOn ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hn hb hV
  let w' (z : SpaceTime × ℝ) : ℝ × (Space × ℝ) := (z.1.1, (z.1.2,z.2))
  have hw' : ContDiff ℝ ∞ w' := (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hH : ContDiffOn ℝ ∞ H Ω := by
    have h := soundFibreEquiv.symm.contDiff.comp_contDiffOn
      (hFibre.comp hw'.contDiffOn (show MapsTo w' Ω S' from fun z hz => ⟨hz.1.1,mem_univ _⟩))
    exact h.congr (fun z _ => (soundFibreEquiv.symm_apply_apply (H z)).symm)
  have hJH : Continuous JH := continuous_orderedWordJet_smul transverseLabelAngleAxis q
    (profileSlabTimeSlice_contDiff hT hFibre j t) m
  exact profile_transverseSpatialInput_mixedWord_le hT v b c ell σ G H t j m q X₂ P₂ C₂ X₀ P₀ C₀
    hv hb hc hell hσ hG hH (profile_centeredIntegrand_eq_oscillatory hT hp hn b M U hb hU)
    (profileCylinder_pointwise_le_of_lpNorm_top hJH hCLp₀ hC₀) hCLp hC₂
    hX₂ hX₂cap hP₂ hP₂cap hX₀ hX₀cap hP₀ hP₀cap

end ChaplyginBlowup.Acoustic
