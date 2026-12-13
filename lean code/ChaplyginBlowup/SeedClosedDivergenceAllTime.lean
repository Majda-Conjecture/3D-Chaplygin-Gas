import ChaplyginBlowup.SeedClosedJacobianTimeGrades
import ChaplyginBlowup.SeedAmplitudeDivergenceGevrey

/-! The ordered time derivative of the physical divergence is the
divergence of that same time derivative, also on the two time faces. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem spatialDivergence_closed_time_grade {T : ℝ} (hT : 0 < T) (a : SpaceTime → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
    ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ (spatialDivergence a) S ∧
    ∀ (t : Icc (0:ℝ) T) (i : ℕ) {A R : ℝ}, 0 ≤ A → 0 ≤ R →
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) a (t,x)) A R →
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (spatialDivergence a) (t,x))
        ((∑ k : Fin 3, ‖(EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖)*(4*R*A)) (4*R) := by
  intro S d sa
  let tr := VectorPotential.coordinateTrace
  let J (u : SpaceTime → Space) (z : SpaceTime) := fderiv ℝ (fun x => u (z.1,x)) z.2
  have rep (u) : spatialDivergence u = tr ∘ J u := by
    funext z
    simp only [tr,J,Function.comp_apply,VectorPotential.coordinateTrace,_root_.sum_apply,comp_apply,apply_apply,
      spatialDivergence,VectorPotential.divergence_eq_coordinate_sum]
    rfl
  obtain ⟨sj,jets⟩ := spatialJacobian_time_jet hT a sa
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨(rep a).symm ▸ tr.contDiff.comp_contDiffOn sj,?_⟩
  intro t i A R hA hR ga
  let u := orderedDerivativeWithin S (d i) a
  have sm : ContDiff ℝ ∞ (fun x : Space => u (t,x)) := contDiffOn_univ.mp
    ((orderedDerivativeWithin_contDiffOn hs sa (d i)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  have eq : (fun x => orderedDerivativeWithin S (d i) (spatialDivergence a) (t,x)) =
      ChaplyginBlowup.divergence (fun x => u (t,x)) := by
    rw [rep a]
    funext x
    have here : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
    calc
      _ = tr (orderedDerivativeWithin S (d i) (J a) (t,x)) := orderedDerivativeWithin_map hs sj tr (d i) here
      _ = tr (J u (t,x)) := congrArg tr (jets i here)
      _ = spatialDivergence u (t,x) := (congrFun (rep u) (t.val,x)).symm
  rw [eq]
  exact ga.divergence sm hA hR

end ChaplyginBlowup.Seed
