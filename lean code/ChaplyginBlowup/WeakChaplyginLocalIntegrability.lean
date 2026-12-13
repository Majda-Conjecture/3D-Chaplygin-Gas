import ChaplyginBlowup.WeightedSoundPhysicalConservativeRows
import ChaplyginBlowup.AcousticMassTransport

/-! The local hypotheses for the original acoustic flux and source follow
from the weak fields in slab L² and the actual coefficient regularity. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem weakChaplyginPair_localIntegrability_of_memLp
    {T : ℝ} {c p f : SpaceTime → ℝ} {v w : SpaceTime → Space}
    (hc : ContDiffOn ℝ 2 c (slabInterior T))
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (hc₀ : ∀ z ∈ (slabInterior T : Set SpaceTime), c z ≠ 0)
    (hp : MemLp p 2 (slabVolume T)) (hw : MemLp w 2 (slabVolume T))
    (hf : MemLp f 2 (slabVolume T)) :
    LocallyIntegrableOn p (slabInterior T) volume ∧
      LocallyIntegrableOn (fun z => vectorFlux (c z) (v z) (w z) (p z)) (slabInterior T) volume ∧
      LocallyIntegrableOn (fun z => (c z)⁻¹^2*f z+
        2*(spatialDivergence v z-materialDerivative v c z/c z)*p z) (slabInterior T) volume := by
  let O : Set SpaceTime := slabInterior T
  have ho : IsOpen O := (slabInterior T).isOpen
  have hp₀ : LocallyIntegrableOn p O volume :=
    (locallyIntegrableOn_openSlab_of_memLp (slabVolume_eq_prod T ▸ hp)).mono_set fun _ hz => hz.1
  have hw₀ : LocallyIntegrableOn w O volume :=
    (locallyIntegrableOn_openSlab_of_memLp (slabVolume_eq_prod T ▸ hw)).mono_set fun _ hz => hz.1
  have hf₀ : LocallyIntegrableOn f O volume :=
    (locallyIntegrableOn_openSlab_of_memLp (slabVolume_eq_prod T ▸ hf)).mono_set fun _ hz => hz.1
  have hInv : ContinuousOn (fun z => (c z)⁻¹) O := hc.continuousOn.inv₀ hc₀
  have hDiv := (spatialDivergence_contDiffOn_one_of_two ho hv).continuousOn
  have hDer := (materialDerivative_contDiffOn_one_of_two ho (hv.of_le (by norm_num)) hc).continuousOn
  have hC : ContinuousOn (fun z => 2*(spatialDivergence v z-materialDerivative v c z/c z)) O :=
    continuousOn_const.mul (hDiv.sub (hDer.div hc.continuousOn hc₀))
  refine ⟨hp₀,?_,?_⟩
  · exact (hw₀.continuousOn_smul ho.isLocallyClosed hInv).sub
      (hp₀.smul_continuousOn ho.isLocallyClosed hv.continuousOn)
  · exact (hf₀.continuousOn_mul (hInv.pow 2) ho.isLocallyClosed).add
      (hp₀.continuousOn_mul hC ho.isLocallyClosed)

end ChaplyginBlowup.Acoustic
