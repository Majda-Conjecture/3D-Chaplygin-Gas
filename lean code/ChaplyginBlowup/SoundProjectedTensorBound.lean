import ChaplyginBlowup.SoundPhysicalSpatialJets
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! Bound the actual spatial tensor of a fixed projection of an
acoustic field by its ordered Cartesian derivatives. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem sound_projected_tensor_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : AcousticFibre →L[ℝ] E) (Z : List (Fin 3) → Space → AcousticFibre)
    (hZ : ∀ l x, HasFDerivAt (Z l) (soundSpatialDifferential (fun i => Z (i::l) x)) x)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (P ∘ Z []) x‖ ≤ ‖P‖*∑ w : Fin n → Fin 3, ‖Z (List.ofFn w) x‖ := by
  have hSmooth := soundSpatialJets_contDiff Z hZ []
  refine (norm_iteratedFDeriv_le_sum_coordinateWord n (P.contDiff.comp hSmooth) x).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [orderedDerivative_map isOpen_univ _ P hSmooth.contDiffOn (mem_univ x),Function.comp_apply,
    ← soundSpatialJets_eq_orderedDerivative Z hZ]
  exact P.le_opNorm _

end ChaplyginBlowup.Acoustic
