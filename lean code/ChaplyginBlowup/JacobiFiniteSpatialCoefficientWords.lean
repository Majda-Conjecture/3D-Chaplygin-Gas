import ChaplyginBlowup.AcousticOrderedEquations
import ChaplyginBlowup.PiolaKineticTimeBounds
import ChaplyginBlowup.ClosedSobolevSpaceTimeRegularity
import ChaplyginBlowup.OrderedPartitionCombinatorics

/-! A spatial word of a physical coefficient has the actual spatial
derivatives on each time slice. The divergence identity only needs
spatial commutation and continuity of the first joint derivative. -/

noncomputable section

open Set Filter MeasureTheory Finset ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

theorem orderedSpatialWord_map_of_C1 {I : Set ℝ} (hI : IsOpen I)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : SpaceTime → E}
    (hf : ∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) f)
      (I ×ˢ (univ : Set Space))) (l : List Space) :
    EqOn (orderedDerivative (spacetimeSpatialWord l) (L ∘ f))
      (L ∘ orderedDerivative (spacetimeSpatialWord l) f) (I ×ˢ (univ : Set Space)) := by
  let O := I ×ˢ (univ : Set Space)
  have hO : IsOpen O := hI.prod isOpen_univ
  induction l with
  | nil => exact fun _ _ => rfl
  | cons e l ih =>
    intro z hz
    change directional (0,e) (orderedDerivative (spacetimeSpatialWord l) (L ∘ f)) z =
      L (directional (0,e) (orderedDerivative (spacetimeSpatialWord l) f) z)
    rw [directional_congr hO (0,e) ih hz]
    exact directional_map L (0,e) (((hf l).contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero)

theorem orderedSpatialWord_slice_of_C1 {I : Set ℝ} (hI : IsOpen I)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
    (hf : ∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) f)
      (I ×ˢ (univ : Set Space))) (l : List Space) (t : ℝ) (ht : t ∈ I) :
    (fun x => orderedDerivative (spacetimeSpatialWord l) f (t,x)) =
      orderedDerivative l (fun x => f (t,x)) := by
  have hO : IsOpen (I ×ˢ (univ : Set Space)) := hI.prod isOpen_univ
  induction l with
  | nil => rfl
  | cons e l ih =>
    funext x
    let g := orderedDerivative (spacetimeSpatialWord l) f
    change directional (0,e) g (t,x) = directional e (orderedDerivative l (fun y => f (t,y))) x
    have hz : (t,x) ∈ I ×ˢ (univ : Set Space) := ⟨ht,mem_univ x⟩
    have hd : DifferentiableAt ℝ g (t,x) :=
      ((hf l).contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
    have hs := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    change HasFDerivAt (fun y => g (t,y))
      ((fderiv ℝ g (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x at hs
    rw [ih] at hs
    exact (congrArg (fun L : Space →L[ℝ] E => L e) hs.fderiv).symm

set_option maxHeartbeats 8000000 in
theorem physicalDivergence_words_of_C1_spatialWords {I : Set ℝ} (hI : IsOpen I)
    {v : SpaceTime → Space}
    (hv : ∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v)
      (I ×ˢ (univ : Set Space)))
    (hvs : ∀ t ∈ I, ContDiff ℝ ∞ (fun x => v (t,x))) :
    let O := I ×ˢ (univ : Set Space)
    let a (i : Fin 3) (y : SpaceTime) := v y i
    (∀ i l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) (a i)) O) ∧
    (∀ l, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) (spatialDivergence v)) O) ∧
      ∀ l y, y ∈ O → orderedDerivative (spacetimeSpatialWord l) (spatialDivergence v) y =
        ∑ i : Fin 3, orderedDerivative (spacetimeSpatialWord (axis i::l)) (a i) y := by
  intro O a
  have hO : IsOpen O := hI.prod isOpen_univ
  have ha (i : Fin 3) (l : List Space) :
      ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) (a i)) O := by
    let L : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (L.contDiff.comp_contDiffOn (hv l)).congr (orderedSpatialWord_map_of_C1 hI L hv l)
  have hSum (l : List Space) :
      EqOn (orderedDerivative (spacetimeSpatialWord l) (spatialDivergence v))
        (fun y => ∑ i : Fin 3, orderedDerivative (spacetimeSpatialWord (l++[axis i])) (a i) y) O := by
    induction l with
    | nil =>
      intro z hz
      have hv' : DifferentiableAt ℝ v z :=
        ((hv []).contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
      change divergence (fun x => v (z.1,x)) z.2 = ∑ i, directional (0,axis i) (a i) z
      rw [divergence_spatial_eq hv']
      apply Finset.sum_congr rfl
      intro i _
      exact (directional_map (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (spatialDirection i) hv').symm
    | cons e l ih =>
      intro z hz
      have hd (i : Fin 3) (_hi : i ∈ (univ : Finset (Fin 3))) :=
        ((ha i (l++[axis i])).contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
      change directional (0,e) (orderedDerivative (spacetimeSpatialWord l) (spatialDivergence v)) z =
        ∑ i : Fin 3, directional (0,e) (orderedDerivative (spacetimeSpatialWord (l++[axis i])) (a i)) z
      rw [directional_congr hO (0,e) ih hz, directional, fderiv_fun_sum hd]
      exact sum_apply _ _ _
  refine ⟨ha,fun l => (ContDiffOn.sum (fun i _ => ha i (l++[axis i]))).congr (hSum l),?_⟩
  intro l y hy
  rw [hSum l hy]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ := congrFun (orderedSpatialWord_slice_of_C1 hI (ha i) (l++[axis i]) y.1 hy.1) y.2
  have h₂ := congrFun (orderedSpatialWord_slice_of_C1 hI (ha i) (axis i::l) y.1 hy.1) y.2
  rw [h₁,h₂]
  have hs : ContDiff ℝ ∞ (fun x => a i (y.1,x)) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (hvs y.1 hy.1)
  rw [orderedDerivative_append_eq]
  exact orderedDerivative_directional isOpen_univ l (axis i) hs.contDiffOn (mem_univ y.2)

end ChaplyginBlowup.Acoustic
