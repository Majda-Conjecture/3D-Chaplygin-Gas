import ChaplyginBlowup.SeedClosedJacobianTimeGrades
import ChaplyginBlowup.SeedUniformTimeProduct
import ChaplyginBlowup.SeedClosedTimeFiniteSum
import ChaplyginBlowup.SeedMaterialQuotientGevrey

/-! Physical Eulerian advection on the closed slab. The coefficient
is differentiated in the sup norm and the transported field in L². -/
noncomputable section
open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem advection_time_grade {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A B R : ℝ} (hT : 0 < T) (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ R) (n : ℕ)
    (t : Icc (0:ℝ) T) (v : SpaceTime → Space) (u : SpaceTime → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let L (i : Fin 3) := (lsmul ℝ ℝ (E := E)).comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ u S →
    (∀ k ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) v (t,x)) A R) →
    (∀ k ≤ n, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) u (t,x)) B R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n)
      (fun z => fderiv ℝ (fun y => u (z.1,y)) z.2 (v z)) (t,x))
      ((2:ℝ)^n*(∑ i : Fin 3, ‖L i‖)*A*(4*R*B)) (2*(4*R)) := by
  intro S d L hv hu gv gu
  let J (z : SpaceTime) := fderiv ℝ (fun x => u (z.1,x)) z.2
  let ev (i : Fin 3) := ContinuousLinearMap.apply ℝ E (axis i)
  let K (i : Fin 3) := ev i ∘ J
  let F (i : Fin 3) (z : SpaceTime) := L i (v z) (K i z)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have je := spatialJacobian_time_jet hT u hu
  have reg (i : Fin 3) : ContDiffOn ℝ ∞ (K i) S := (ev i).contDiff.comp_contDiffOn je.1
  have fs (i : Fin 3) : ContDiffOn ℝ ∞ (F i) S := ((L i).contDiff.comp_contDiffOn hv).clm_apply (reg i)
  have gd (i : Fin 3) (j : ℕ) (hj : j ≤ n) :
      SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d j) (K i) (t,x)) (4*R*B) (4*R) := by
    have sm : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S (d j) u (t,x)) := contDiffOn_univ.mp
      ((orderedDerivativeWithin_contDiffOn hs hu (d j)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property,mem_univ x⟩))
    have eq (x : Space) : orderedDerivativeWithin S (d j) (K i) (t,x) =
        directional (axis i) (fun y => orderedDerivativeWithin S (d j) u (t,y)) x := by
      have hz : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
      rw [show K i = (ev i) ∘ J from rfl,orderedDerivativeWithin_map hs je.1 (ev i) (d j) hz]
      exact congrArg (ev i) (je.2 j hz)
    simp_rw [eq]
    exact (gu j hj).directional sm hb hr i
  have rep (z : SpaceTime) : J z (v z) = ∑ i, F i z := by
    have basis : (∑ i : Fin 3, v z i • axis i) = v z := by
      simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply]
        using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v z)
    calc
      _ = J z (∑ i : Fin 3, v z i • axis i) := congrArg (J z) basis.symm
      _ = _ := by rw [map_sum]; exact sum_congr rfl fun i _ => map_smul _ _ _
  have equality : (fun z => fderiv ℝ (fun x => u (z.1,x)) z.2 (v z)) = fun z => ∑ i, F i z := funext rep
  rw [equality]
  have cost : (∑ i : Fin 3, (2:ℝ)^n*(‖L i‖*A*(4*R*B))) = 2^n*(∑ i : Fin 3, ‖L i‖)*A*(4*R*B) := by
    rw [← Finset.mul_sum,← sum_mul,← sum_mul]; ring
  rw [← cost]
  apply closedWord_sum_spatial_grade hT t (d n) univ F _ (fun i _ => fs i)
  intro i _
  exact bilinear_time_uniform_grade (L i) hT (by positivity) ha (by positivity) n t v (K i) hv (reg i)
    (fun j hj => spatialGevreySup_mono ha hr le_rfl (by linarith) (gv j hj)) (gd i)

end ChaplyginBlowup.Seed
