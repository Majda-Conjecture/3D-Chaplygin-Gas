import ChaplyginBlowup.ClosedSlabSpatialSliceJets
import ChaplyginBlowup.ClosedSlabInverseFlowSmooth
import ChaplyginBlowup.SmoothParticleFlowJoint
import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.PhysicalClosedSlabEssentialBounds

/-! Bootstrap both actual particle maps on the same closed physical slab
from the smooth velocity and its closed spatial traces. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 13000000 in
theorem closedSlab_particleMaps_contDiffOn_of_velocity {T : ℝ} (hT : 0 < T)
    (Φ : ℝ → Space ≃ₜ Space) {v : SpaceTime → Space}
    (hv : ContDiff ℝ 2 v) (Pv : ClosedBackgroundSobolevPath hT v 0) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    ClosedSlabFlowRegularity T X v → (∀ x, X (0,x) = x) →
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ 1 Y S →
    ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S := by
  intro S X Y hFlow hStart hVs hY₁
  let I := Icc (0:ℝ) T
  obtain ⟨hSlices,_,_,hWords,_,_⟩ := Pv.physical_coefficients isOpen_univ hv.contDiffOn (subset_univ S)
  have hJ : HasContinuousBoundedSpatialDerivativesTo 0
      (fun (t : I) x => velocityJacobian v (t,x)) := (hWords 1).fderiv hSlices
  let L := lpNorm (velocityJacobian v) ⊤ (slabVolume T)
  have hGrad (t : I) (x : Space) : ‖velocityJacobian v (t,x)‖ ≤ L :=
    (hJ.norm_le_slab_lpNorm (f := velocityJacobian v) hT).2 (t,x) ⟨t.property,mem_univ x⟩
  obtain ⟨A,P,hP,hAV,hPX,hEq⟩ := exists_particle_paths_of_closed_flow hT.le (L := L)
    lpNorm_nonneg (fun t ht x => hFlow.path_rate ⟨t,ht⟩ x) hStart hSlices hWords hGrad
  let v₀ (z : SpaceTime) := A.field (projIcc 0 T hT.le z.1) z.2
  have hRate (m : ℕ) : ContDiffOn ℝ ∞
      (fun z : SpaceTime => iteratedFDeriv ℝ m (fun x => v₀ (z.1,x)) z.2) S := by
    apply (closedSlab_spatialSlice_iteratedFDeriv_contDiffOn hT hVs m).congr
    intro z hz
    change iteratedFDeriv ℝ m (fun x => A.field (projIcc 0 T hT.le z.1) x) z.2 = _
    rw [projIcc_of_mem hT.le hz.1]
    exact congrArg (fun w : Space → Space => iteratedFDeriv ℝ m w z.2) (funext (hAV ⟨z.1,hz.1⟩))
  have hSmooth := smoothParticleFlow_contDiffOn hT A hP hEq hRate
  have hX : ContDiffOn ℝ ∞ X S := hSmooth.congr fun z hz => by
    change X z = P z.2 (projIcc 0 T hT.le z.1)
    rw [projIcc_of_mem hT.le hz.1]
    exact (hPX z.2 ⟨z.1,hz.1⟩).symm
  exact ⟨hX,closedSlab_inverseFlow_contDiffOn_of_smooth_forward hT Φ hX hY₁⟩

end ChaplyginBlowup.Acoustic
