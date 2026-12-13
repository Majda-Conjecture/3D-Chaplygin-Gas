import ChaplyginBlowup.SeedGevreySpatialSupProducts
import ChaplyginBlowup.MomentumTime

/-! A closed-slab product rule retaining the separate sizes of each
time derivative. Used successively on J a, its pairing with the reciprocal
normal, and the inverse sound speed in the first longitudinal coefficient. -/
noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 2500000 in
theorem bilinear_closedTime_gevreySup {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F →L[ℝ] G) {T t R A A' B B' : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (hR : 0 ≤ R) (ha : 0 ≤ A) (ha' : 0 ≤ A') (hb : 0 ≤ B) (hb' : 0 ≤ B')
    {u : SpaceTime → E} {v : SpaceTime → F} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Dt {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (f : SpaceTime → H) (z : SpaceTime) :=
      fderivWithin ℝ f S z (1,0)
    ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ v S →
    SpatialGevreySup (fun x => u (t,x)) A R → SpatialGevreySup (fun x => Dt u (t,x)) A' R →
    SpatialGevreySup (fun x => v (t,x)) B R → SpatialGevreySup (fun x => Dt v (t,x)) B' R →
    SpatialGevreySup (fun x => P (u (t,x)) (v (t,x))) (‖P‖*A*B) (2*R) ∧
    SpatialGevreySup (fun x => fderivWithin ℝ (fun z => P (u z) (v z)) S (t,x) (1,0))
      (‖P‖*(A'*B+A*B')) (2*R) := by
  intro S Dt hu hv hU hUt hV hVt
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hSlice {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {f : SpaceTime → H}
      (hf : ContDiffOn ℝ ∞ f S) : ContDiff ℝ ∞ (fun x => f (t,x)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht,mem_univ x⟩))
  have hus := hSlice hu
  have hvs := hSlice hv
  have hds := hSlice ((hu.fderivWithin hS (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((1,0):SpaceTime))))
  have hes := hSlice ((hv.fderivWithin hS (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((1,0):SpaceTime))))
  refine ⟨SpatialGevreySup.bilinear P hus hvs ha hb hR hU hV,?_⟩
  have heq (x : Space) : fderivWithin ℝ (fun z => P (u z) (v z)) S (t,x) (1,0) =
      P (Dt u (t,x)) (v (t,x)) + P (u (t,x)) (Dt v (t,x)) := by
    have hz : (t,x) ∈ S := ⟨ht,mem_univ x⟩
    have h₁ := P.hasFDerivAt.comp_hasFDerivWithinAt (t,x)
      ((hu.differentiableOn (by simp) _ hz).hasFDerivWithinAt)
    have h₂ := h₁.clm_apply ((hv.differentiableOn (by simp) _ hz).hasFDerivWithinAt)
    rw [show fderivWithin ℝ (fun z => P (u z) (v z)) S (t,x) = _ from h₂.fderivWithin (hS _ hz)]
    exact add_comm _ _
  simp_rw [heq]
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact (SpatialGevreySup.bilinear P hds hvs ha' hb hR hUt hV).add
    ((P.contDiff.comp hds).clm_apply hvs) ((P.contDiff.comp hus).clm_apply hes)
    (SpatialGevreySup.bilinear P hus hes ha hb' hR hU hVt)

end ChaplyginBlowup.Seed
