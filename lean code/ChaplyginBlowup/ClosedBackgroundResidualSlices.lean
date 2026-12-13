import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.JacobiBackgroundClosedJets
import ChaplyginBlowup.SpatialOperatorEntries

/-! Spatial smoothness and bounded paths of the mass and differentiated
momentum residual of the original background, up to both time endpoints. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- Both residuals use the actual physical time derivatives. Their spatial
smoothness holds on each closed-time slice of the given background. -/
theorem physical_residuals_smooth_on_closed_slices {T : ℝ} {U : Set SpaceTime}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (hU : IsOpen U)
    (hSU : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ U)
    (hCJ : ContDiffOn ℝ 2 c U) (hVJ : ContDiffOn ℝ 2 v U)
    (hc : ∀ (t : Icc (0:ℝ) T) x, 0 < c (t,x))
    (hC : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hCdt : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => directional (1,0) c (t,x)))
    (hV : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hVdt : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => directional (1,0) v (t,x))) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => relativeMassResidual ρ v (t,x))) ∧
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => velocityJacobian (momentumResidual ρ v) (t,x))) := by
  intro ρ
  have h (t : Icc (0:ℝ) T) := residuals_contDiff_spaceSlice_of_contDiffTwo hU
    (t := (t:ℝ)) (fun x => hSU ⟨t.property,mem_univ x⟩) hCJ hVJ (hc t)
    (hC t) (hV t) (hCdt t) (hVdt t)
  exact ⟨fun t => (h t).1,fun t => (h t).2.fderiv_right (m := ∞) (by simp)⟩

/-- The Sobolev path of the actual nine residual entries supplies the bounded
operator path used in the differentiated pressure and acoustic equations. -/
theorem spatialOperator_bounded_path_of_entries {T : ℝ} {m n : ℕ} (hn : n+2 ≤ m)
    (A : Icc (0:ℝ) T → Space → Space →L[ℝ] Space) (hA : ∀ t, ContDiff ℝ ∞ (A t))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (hE : ∀ t, HasSpatialWeakDerivativesTo m (fun l => E l t))
    (hRep : ∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x => spatialOperatorEntries (A t x)) :
    HasContinuousBoundedSpatialDerivativesTo n A := by
  have hS (t) := spatialOperatorEntries.contDiff.comp (hA t)
  have hP := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace hn E _ hS hE hRep
  have hId : (fun t x => spatialMatrixAction (spatialOperatorEntries (A t x))) = A := by
    funext t x
    exact ContinuousLinearMap.ext (spatialMatrixAction_entries_apply _)
  rw [← hId]
  exact hP.map spatialMatrixAction hS

end ChaplyginBlowup.Acoustic
