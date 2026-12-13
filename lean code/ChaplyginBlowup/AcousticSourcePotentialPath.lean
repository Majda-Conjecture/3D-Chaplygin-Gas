import ChaplyginBlowup.AcousticContinuousPotential
import ChaplyginBlowup.TimeSubspaceProjection

/-! A square-integrable gradient source has its actual canonical L⁶
potential, also square-integrable in time. -/

noncomputable section

open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 3200000 in
theorem exists_gradientSource_potentialPath {T : ℝ} (F : TimeL2 T EnergySpace)
    (hF : F ∈ timeSubspace AcousticGradientConstraint T) :
    ∃ B : ℝ → Potential, MemLp B 2 (timeMeasure T) ∧
      ∀ᵐ t ∂timeMeasure T, (B t,acousticVectorL2 (F t)) ∈ homogeneousSpace (volume : Measure Space) := by
  let P := (gradientSpace (volume : Measure Space)).orthogonalProjectionOnto
  let L := P.comp acousticVectorL2
  let g (t : ℝ) := L (F t)
  let B (t : ℝ) := potentialOf (g t)
  have hg : MemLp g 2 (timeMeasure T) := L.comp_memLp' (Lp.memLp F)
  obtain ⟨C,hC⟩ := potential_estimate (volume : Measure Space) 1 (by simp)
  have hBm : AEStronglyMeasurable B (timeMeasure T) :=
    potentialOf_continuous.comp_aestronglyMeasurable hg.1
  have hBg (t : ℝ) : ‖B t‖ ≤ (C:ℝ)*‖g t‖ := by
    let pair : Potential × Fields (volume : Measure Space) := (potentialOf (g t),(g t).val)
    have hp : pair ∈ homogeneousSpace (volume : Measure Space) := potentialOf_mem (g t)
    change ‖pair.1‖ ≤ (C:ℝ)*‖pair.2‖
    exact hC pair hp
  have hB : MemLp B 2 (timeMeasure T) :=
    (hg.norm.const_mul (C:ℝ)).mono' hBm (Eventually.of_forall hBg)
  refine ⟨B,hB,?_⟩
  filter_upwards [(mem_timeSubspace_iff AcousticGradientConstraint F).1 hF] with t ht
  have hmem := (mem_acousticGradientConstraint_iff _).1 ht
  have h := (gradientSpace (volume : Measure Space)).starProjection_eq_self_iff.2 hmem
  have he : (g t).val = acousticVectorL2 (F t) := h
  have hp := potentialOf_mem (g t)
  rwa [he] at hp

end ChaplyginBlowup.Acoustic
