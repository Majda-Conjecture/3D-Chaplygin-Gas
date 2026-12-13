import ChaplyginBlowup.PiolaKineticTimeBounds

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem orderedDerivative_eq_at_spatial_slice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set SpaceTime} (hO : IsOpen O) {F : SpaceTime → E} (hF : ContDiffOn ℝ ∞ F O)
    {t : ℝ} (ht : ∀ x : Space, (t,x) ∈ O) (l : List Space) (x : Space) :
    orderedDerivative (spacetimeSpatialWord l) F (t,x) =
      orderedDerivative l (fun y : Space => F (t,y)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    let G := orderedDerivative (spacetimeSpatialWord l) F
    have hG := orderedDerivative_contDiffOn hO (spacetimeSpatialWord l) hF
    have h := ((hG.contDiffAt (hO.mem_nhds (ht x))).differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)
    change HasFDerivAt (fun y : Space => G (t,y))
      ((fderiv ℝ G (t,x)).comp (inr ℝ ℝ Space)) x at h
    have hSlice : (fun y : Space => G (t,y)) = orderedDerivative l (fun y : Space => F (t,y)) := funext ih
    rw [hSlice] at h
    change fderiv ℝ G (t,x) (0,e) = fderiv ℝ (orderedDerivative l (fun y : Space => F (t,y))) x e
    exact (congrArg (fun A : Space →L[ℝ] E => A e) h.fderiv).symm

end ChaplyginBlowup.Acoustic
