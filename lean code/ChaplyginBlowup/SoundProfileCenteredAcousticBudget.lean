import ChaplyginBlowup.SoundProfileCenteredKnownAcousticForcing
import ChaplyginBlowup.SoundProfileCenteredPhysicalVelocity
import ChaplyginBlowup.SoundProfileTransverseSpatialBudget

/-! Keep the full centered known force, including its sound component,
in the same two physical cylinder norms as the longitudinal profile. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray Angle

set_option maxHeartbeats 9500000 in
theorem profile_centeredKnownForcing_cylinder_bounds {T w R : ℝ} (hT : 0 < T)
    {n : ℕ} (hn : 1 ≤ n) (b : SpaceTime → Space) (M : ℕ → SpaceTime → SoundState)
    (U : ℕ → SoundProfile) (t : Icc (0:ℝ) T) (k m : ℕ) (q : ℝ) {B₂ B₀ : ℝ} :
    let p := 2*Real.pi
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Λ := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
    let V₀ := Function.update V n (U n)
    let H := profileOscillatoryIntegrand T n b (Function.update M n 0) (Function.update U n 0)
    let G := closedProfileKnownForcing T n b V₀
    let C (z : SpaceTime × ℝ) := G z-averageOf p (fun θ => G (z.1,θ))
    let J := profileSlabTimeWordJet d q (profileSoundFibre H) k t m
    let K := profileSlabTimeWordJet d q (profileSoundFibre C) k t m
    ContDiffOn ℝ ∞ b S →
    (∀ i ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    ContDiffOn ℝ ∞ (profileSoundFibre H) Λ →
    MemLp J 2 (profileCylinderMeasure w R) → lpNorm J 2 (profileCylinderMeasure w R) ≤ B₂ →
    MemLp J ∞ (profileCylinderMeasure 0 R) → lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ B₀ →
    ContDiffOn ℝ ∞ C Ω ∧
    MemLp K 2 (profileCylinderMeasure w R) ∧ lpNorm K 2 (profileCylinderMeasure w R) ≤ 2*B₂ ∧
    MemLp K ∞ (profileCylinderMeasure 0 R) ∧ lpNorm K ∞ (profileCylinderMeasure 0 R) ≤ 2*B₀ := by
  intro p S Ω Λ d V V₀ H G C J K hb hPrev hHf hJ₂ h₂ hJ₀ h₀
  have hp : 0 < p := by dsimp only [p]; positivity
  obtain ⟨hG,hEq⟩ := profile_centeredKnownForcing_eq_earlierProfiles hT hp hn b M U hb hPrev
  have hA : ContDiffOn ℝ ∞ (fun z => averageOf p (fun θ => G (z,θ))) S :=
    (intervalIntegral_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
      ((convex_Icc _ _).prod convex_univ) ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hp.le hG).const_smul p⁻¹
  have hC : ContDiffOn ℝ ∞ C Ω := hG.sub (hA.comp contDiff_fst.contDiffOn (fun _ hz => hz.1))
  let e (z : SpaceTime × ℝ) : ℝ × (Space × ℝ) := (z.1.1,(z.1.2,z.2))
  have he : ContDiff ℝ ∞ e :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hH : ContDiffOn ℝ ∞ H Ω :=
    soundFibreEquiv.symm.contDiff.comp_contDiffOn (hHf.comp he.contDiffOn
      (fun _ hz => ⟨hz.1.1,mem_univ _⟩))
  have hJ : Continuous J := continuous_orderedWordJet_smul d q (profileSlabTimeSlice_contDiff hT hHf k t) m
  have hSup := profileCylinder_pointwise_le_of_lpNorm_top hJ hJ₀ h₀
  let μ := densityMeasure (fun x : Space => (conjugatingWeight w R x)^2)
  have hμ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal
    (((conjugatingWeight_contDiff w R).pow 2).continuous)
  let : SigmaFinite μ := sigmaFinite_of_locallyFinite
  let L := ContinuousLinearMap.id ℝ AcousticFibre
  have hL : ‖L‖ ≤ 1 := by dsimp only [L]; exact norm_id_le
  have h := profile_centered_mixedWord_le_of_readout hT hp (μ := μ) L hL G H t k m q hH hEq hSup hJ₂ h₂
  change (∀ x θ, θ ∈ Icc 0 p → ‖K (x,θ)‖ ≤ 2*B₀) ∧
    MemLp K 2 (profileCylinderMeasure w R) ∧ lpNorm K 2 (profileCylinderMeasure w R) ≤ 2*B₂ at h
  have hAngle : ∀ᵐ z ∂profileCylinderMeasure 0 R, z.2 ∈ Icc 0 p := by
    have hRestrict : profileCylinderMeasure 0 R = ((volume : Measure Space).prod (volume : Measure ℝ)).restrict
        ((univ : Set Space) ×ˢ Ico 0 p) := by
      rw [profileCylinderMeasure_zero_weight, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hRestrict]
    exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ico)).mono
      (fun z hz => Ico_subset_Icc_self hz.2)
  have hAE : ∀ᵐ z ∂profileCylinderMeasure 0 R, ‖K z‖ ≤ 2*B₀ :=
    hAngle.mono (fun z hz => h.1 z.1 z.2 hz)
  have hK : Continuous K := continuous_orderedWordJet_smul d q
    (profileSlabTimeSlice_contDiff hT (profileSoundFibre_contDiffOn hC) k t) m
  have hm : MemLp K ∞ (profileCylinderMeasure 0 R) := memLp_top_of_bound hK.aestronglyMeasurable _ hAE
  refine ⟨hC,h.2.1,h.2.2,hm,?_⟩
  have hNonneg : 0 ≤ B₀ := (norm_nonneg _).trans (hSup 0 0 ⟨le_rfl,hp.le⟩)
  rw [← toReal_eLpNorm hm.1,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hAE)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end ChaplyginBlowup.Acoustic
