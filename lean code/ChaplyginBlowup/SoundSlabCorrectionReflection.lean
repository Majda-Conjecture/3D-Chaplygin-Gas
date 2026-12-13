import ChaplyginBlowup.SoundLinearizedJetReflection
import ChaplyginBlowup.SoundProfileResidualJets

/-! Extend the forced Euler reflection-average argument to the actual
closed-slab linearized Chaplygin equation. The average retains the
zero initial sound correction. See Alpöge–Buckmaster's S4/Iteration.lean
in fluid_lean at d0124689230b58b4f86e7b90ac59de06404b3b6b. -/

noncomputable section

open Set Filter
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem fderivWithin_reflectSoundCorrection {S : Set SpaceTime}
    (hS : UniqueDiffOn ℝ S) (hR : MapsTo soundSpaceReflect S S)
    {U : SpaceTime → SoundState} (hU : DifferentiableOn ℝ U S) {z : SpaceTime} (hz : z ∈ S) :
    fderivWithin ℝ (reflectSoundCorrection U) S z =
      soundJetReflect (fderivWithin ℝ U S (soundSpaceReflect z)) := by
  have hD := (hU _ (hR hz)).hasFDerivWithinAt
  exact (soundStateReflect.hasFDerivAt.comp_hasFDerivWithinAt z
    (hD.comp z soundSpaceReflect.hasFDerivAt.hasFDerivWithinAt hR)).fderivWithin (hS z hz)

theorem soundJetResidualWithin_indicator_reflect {S : Set SpaceTime}
    (hS : UniqueDiffOn ℝ S) (hR : MapsTo soundSpaceReflect S S)
    {U : SpaceTime → SoundState} (hU : DifferentiableOn ℝ U S)
    (hEven : EqOn (reflectSoundCorrection U) U S) :
    let Φ := S.indicator (fun z => soundJetResidual (U z) (fderivWithin ℝ U S z))
    EqOn (reflectSoundCorrection Φ) Φ S := by
  intro Φ z hz
  have hD := fderivWithin_reflectSoundCorrection hS hR hU hz
  have he : soundJetReflect (fderivWithin ℝ U S (soundSpaceReflect z)) = fderivWithin ℝ U S z :=
    hD.symm.trans (fderivWithin_congr' hEven hz)
  change soundStateReflect (Φ (soundSpaceReflect z)) = Φ z
  simp only [Φ,Set.indicator_of_mem hz,Set.indicator_of_mem (hR hz)]
  rw [← soundJetResidual_reflect,he]
  exact congrArg (fun x => soundJetResidual x (fderivWithin ℝ U S z)) (hEven hz)

def soundJetLinearizationWithin (S : Set SpaceTime) (Z W : SpaceTime → SoundState) (z : SpaceTime) :
    SoundState :=
  soundJetResidual (Z z) (fderivWithin ℝ W S z)+soundSpaceOperator (W z) (fderivWithin ℝ Z S z)

theorem soundJetLinearizationWithin_continuousOn {S : Set SpaceTime} (hS : UniqueDiffOn ℝ S)
    {Z W : SpaceTime → SoundState} (hZ : ContDiffOn ℝ ∞ Z S) (hW : ContDiffOn ℝ ∞ W S) :
    ContinuousOn (soundJetLinearizationWithin S Z W) S := by
  have hA := hZ.fderivWithin hS (m := ∞) (by simp)
  have hB := hW.fderivWithin hS (m := ∞) (by simp)
  exact (((hB.clm_apply contDiffOn_const).add (soundSpace_contDiffOn hZ hB)).add
    (soundSpace_contDiffOn hW hA)).continuousOn

theorem soundJetLinearizationWithin_eq_open {S O : Set SpaceTime} (hO : IsOpen O) (hOS : O ⊆ S)
    {Z W : SpaceTime → SoundState} (hZ : DifferentiableOn ℝ Z O) (hW : DifferentiableOn ℝ W O) :
    EqOn (soundJetLinearizationWithin S Z W)
      (soundLinearization (fun z => (Z z).fst) (fun z => (Z z).snd)
        (fun z => (W z).fst) (fun z => (W z).snd)) O := by
  intro z hz
  have hn := hO.mem_nhds hz
  have hs := mem_of_superset hn hOS
  rw [soundJetLinearizationWithin,fderivWithin_of_mem_nhds hs,fderivWithin_of_mem_nhds hs,
    soundLinearization_eq_firstJets ((hZ z hz).differentiableAt hn) ((hW z hz).differentiableAt hn)]

set_option maxHeartbeats 7700000 in
theorem soundLinearization_averageCorrection_closedSlab {T : ℝ} (hT : 0 < T)
    {Z W F : SpaceTime → SoundState} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ W S → ContinuousOn F S →
    EqOn (reflectSoundCorrection Z) Z S → EqOn (reflectSoundCorrection F) F S →
    EqOn (soundJetLinearizationWithin S Z W) F S →
    (∀ x, (W (0,x)).snd = 0) →
    let V := averageSoundCorrection W
    ContDiffOn ℝ ∞ V S ∧ EqOn (reflectSoundCorrection V) V S ∧
      (∀ x, (V (0,x)).snd = 0) ∧ EqOn (soundJetLinearizationWithin S Z V) F S := by
  intro S hZ hW hF hParity hForce hEq h₀ V
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hMap : MapsTo soundSpaceReflect O O := fun z hz => ⟨hz.1,mem_univ _⟩
  have hMapS : MapsTo soundSpaceReflect S S := fun z hz => ⟨hz.1,mem_univ _⟩
  have hW' : ContDiffOn ℝ ∞ (reflectSoundCorrection W) S :=
    soundStateReflect.contDiff.comp_contDiffOn (hW.comp soundSpaceReflect.contDiff.contDiffOn hMapS)
  have hV : ContDiffOn ℝ ∞ V S := by
    change ContDiffOn ℝ ∞ (fun z => (1/2:ℝ) • (W z+reflectSoundCorrection W z)) S
    exact (hW.add hW').const_smul (1/2:ℝ)
  refine ⟨hV,fun z _ => congrFun (averageSoundCorrection_reflection W) z,
    averageSoundCorrection_initial h₀,?_⟩
  have hInterior : EqOn (soundJetLinearizationWithin S Z V) F O := by
    have hZd := (hZ.mono hOS).differentiableOn (by simp)
    have hWd := (hW.mono hOS).differentiableOn (by simp)
    have hVd := (hV.mono hOS).differentiableOn (by simp)
    have hEq' : EqOn (soundLinearization (fun z => (Z z).fst) (fun z => (Z z).snd)
        (fun z => (W z).fst) (fun z => (W z).snd)) F O :=
      (soundJetLinearizationWithin_eq_open hO hOS hZd hWd).symm.trans (hEq.mono hOS)
    exact (soundJetLinearizationWithin_eq_open hO hOS hZd hVd).trans
      (soundLinearization_averageCorrection_eqOn hO hMap hZd hWd
        (hParity.mono hOS) (hForce.mono hOS) hEq')
  apply EqOn.of_subset_closure hInterior (soundJetLinearizationWithin_continuousOn hS hZ hV) hF hOS
  change S ⊆ closure (Ioo (0:ℝ) T ×ˢ (univ : Set Space))
  rw [closure_prod_eq,closure_Ioo hT.ne,closure_univ] <;> exact Subset.rfl

end ChaplyginBlowup.Acoustic

