import ChaplyginBlowup.SeedAdvectionHigherTime
import ChaplyginBlowup.SeedClosedTimeDifferenceGrade

/-! Successive Eulerian time derivatives from the very same forced
transport equation, without differentiating an independently chosen solution. -/
noncomputable section
open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem forced_transport_next_time_grade {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A V H F R μ : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hF : 0 ≤ F) (hR : 0 ≤ R) (hμ : 0 ≤ μ) (n : ℕ) (t : Icc (0:ℝ) T)
    (v : SpaceTime → Space) (B : SpaceTime → E →L[ℝ] E) (u G : SpaceTime → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
    let D := ∑ i : Fin 3, ‖(lsmul ℝ ℝ (E := E)).comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ B S → ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ G S →
    (∀ z ∈ S, fderivWithin ℝ u S z (1,v z) = B z (u z)+G z) →
    (∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) B (t,x)) (A*μ) R) →
    (∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) v (t,x)) (V*μ) R) →
    (∀ j ≤ n, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d j) u (t,x)) (H*μ) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d n) G (t,x)) (F*μ^2) R →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d (n+1)) u (t,x))
      (((2:ℝ)^n*(‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖*A*H+D*V*(4*R*H))+F)*μ^2) (2*(4*R)) := by
  intro S d D hv hB hu hG law gB gv gu gf
  let C := ContinuousLinearMap.id ℝ (E →L[ℝ] E)
  let a (z : SpaceTime) := B z (u z)
  let b (z : SpaceTime) := fderiv ℝ (fun y => u (z.1,y)) z.2 (v z)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sa : ContDiffOn ℝ ∞ a S := hB.clm_apply hu
  have sb : ContDiffOn ℝ ∞ b S := (spatialJacobian_time_jet hT u hu).1.clm_apply hv
  have ae := bilinear_time_uniform_grade C hT hR (mul_nonneg hA hμ) (mul_nonneg hH hμ) n t B u hB hu gB gu
  have be := advection_time_grade hT (mul_nonneg hV hμ) (mul_nonneg hH hμ) hR n t v u hv hu gv gu
  have oe : EqOn (fun z => fderivWithin ℝ u S z (1,0)) (fun z => a z+G z-b z) S := by
    intro z hz
    let L := fderivWithin ℝ u S z
    have aₓ : L (0,v z) = b z :=
      (congrArg (fun J : Space →L[ℝ] E => J (v z)) (fderiv_spaceSlice (hu.differentiableOn (by simp)) hz.1 z.2)).symm
    have q := law z hz
    change L (1,v z) = a z+G z at q
    rw [show ((1:ℝ),v z) = (1,0)+(0,v z) by simp,map_add,aₓ] at q
    exact eq_sub_of_add_eq q
  have grade := closedWord_add_spatial_grade hT t (d n) a G sa hG
    (spatialGevreyL2_mono (by positivity) (by positivity) le_rfl (show 2*R ≤ 2*(4*R) by linarith) ae)
    (spatialGevreyL2_mono (mul_nonneg hF (sq_nonneg μ)) hR le_rfl (by linarith) gf)
  have total := closedWord_sub_spatial_grade hT t (d n) (fun z => a z+G z) b (sa.add hG) sb grade be
  have eq (x : Space) : orderedDerivativeWithin S (d (n+1)) u (t,x) =
      orderedDerivativeWithin S (d n) (fun z => a z+G z-b z) (t,x) := by
    have hz : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
    exact (orderedDerivativeWithin_slab_directional hT (d n) (1,0) hu hz).symm.trans
      (orderedDerivativeWithin_congr_eqOn oe (d n) hz)
  simp_rw [eq]
  convert total using 1
  dsimp only [C,D]
  ring

end ChaplyginBlowup.Seed
