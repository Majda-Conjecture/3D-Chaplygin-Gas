import ChaplyginBlowup.SoundSlabCorrectionReflection
import ChaplyginBlowup.SoundMeanMomentumReadout
import ChaplyginBlowup.SoundWeightedQuadratic
import ChaplyginBlowup.CylindricalJets

/-! Read the momentum equation on a spatial slice of the actual
closed-slab linear solution, including the two time faces. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 13500000 in
theorem soundMean_momentumInput_of_slabLinearization {T : ℝ} (hT : 0 < T)
    {W L F : SpaceTime → SoundState} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let E := soundFibreEquiv
    DifferentiableOn ℝ W S → DifferentiableOn ℝ L S →
    EqOn (soundJetLinearizationWithin S W L) F S →
    ∀ z ∈ S, fderivWithin ℝ (E ∘ L) S z (1,0) =
      (∑ i : Fin 3, soundPrincipal (axis i) (E (W z))
        (fderiv ℝ (fun x => E (L (z.1,x))) z.2 (axis i)))+
      linearSoundLowerFromSpatialDerivative (fderiv ℝ (fun x => E (W (z.1,x))) z.2) (E (L z))+
      E (F z) := by
  intro S E hW hL hEq z hz
  let U := E ∘ L
  let Z := E ∘ W
  have hZ : DifferentiableOn ℝ Z S := E.differentiable.comp_differentiableOn hW
  have hU : DifferentiableOn ℝ U S := E.differentiable.comp_differentiableOn hL
  have hFibre := soundLinearizationWithin_eq_fibre_coordinates
    ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hW hL hz
  change E (soundJetLinearizationWithin S W L z) =
    fderivWithin ℝ U S z (1,0) -
      ((∑ i : Fin 3, soundPrincipal (axis i) (Z z) (fderivWithin ℝ U S z (0,axis i)))+
        ∑ i : Fin 3, soundPrincipal (axis i) (U z) (fderivWithin ℝ Z S z (0,axis i))) at hFibre
  rw [hEq hz] at hFibre
  have hMove := (sub_eq_iff_eq_add.mp hFibre.symm).trans (add_comm _ _)
  have hRead (G : SpaceTime → AcousticFibre) (hG : DifferentiableOn ℝ G S) (i : Fin 3) :
      fderivWithin ℝ G S z (0,axis i) = fderiv ℝ (fun x => G (z.1,x)) z.2 (axis i) := by
    have he := fderiv_spaceSlice hG hz.1 z.2
    exact (congrArg (fun A : Space →L[ℝ] AcousticFibre => A (axis i)) he).symm
  simp only [hRead U hU,hRead Z hZ] at hMove
  change _ = (∑ i : Fin 3, soundPrincipal (axis i) (Z z)
      (fderiv ℝ (fun x => U (z.1,x)) z.2 (axis i)))+
    linearSoundLowerFromSpatialDerivative (fderiv ℝ (fun x => Z (z.1,x)) z.2) (U z)+E (F z)
  simpa only [linearSoundLowerFromSpatialDerivative,sum_apply,comp_apply,apply_apply,flip_apply] using hMove

end ChaplyginBlowup.Acoustic
