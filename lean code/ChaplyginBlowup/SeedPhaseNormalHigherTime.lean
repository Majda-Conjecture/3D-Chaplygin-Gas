import ChaplyginBlowup.SeedClosedJacobianTimeGrades
import ChaplyginBlowup.SeedUniformClosedTimeSup
import ChaplyginBlowup.SeedClosedTimeDifferenceGrade
import ChaplyginBlowup.SeedPhaseNormalTimeGrade

/-! Differentiate the true transported normal. Every positive time order
is forced by terms containing the background velocity or one of its
derivatives, so even the undifferentiated normal needs only a fixed bound. -/
noncomputable section
open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)
/-- Subtraction of two actual closed-slab jets in the spatial Gevrey sup norm. -/
theorem closedWord_sub_spatial_sup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A B R : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T) (l : List SpaceTime) (f g : SpaceTime → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ g S →
    SpatialGevreySup (fun x => orderedDerivativeWithin S l f (t,x)) A R →
    SpatialGevreySup (fun x => orderedDerivativeWithin S l g (t,x)) B R →
    SpatialGevreySup (fun x => orderedDerivativeWithin S l (fun z => f z-g z) (t,x)) (A+B) R := by
  intro S hf hg gf gg
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have jet {w : SpaceTime → E} (hw : ContDiffOn ℝ ∞ w S) :
      ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S l w (t,x)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs hw l).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun (x : Space) _ => ⟨t.property,mem_univ x⟩))
  let L := -ContinuousLinearMap.id ℝ E
  have form (x : Space) : orderedDerivativeWithin S l (fun z => f z-g z) (t,x) =
      orderedDerivativeWithin S l f (t,x)+(-orderedDerivativeWithin S l g (t,x)) := by
    have hz : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
    have eq : (fun z => f z-g z) = f+(L ∘ g) := by funext z; exact sub_eq_add_neg _ _
    rw [eq,orderedDerivativeWithin_add_eq hs hf (L.contDiff.comp_contDiffOn hg) l hz,Pi.add_apply,
      orderedDerivativeWithin_map hs hg L l hz]
    rfl
  simp_rw [form]
  simpa only [sub_eq_add_neg] using gf.sub (jet hf) (jet hg) gg

theorem phaseNormal_next_time_grade {T R M V μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hM : 0 ≤ M) (hV : 0 ≤ V) (hμ : 0 ≤ μ) (n : ℕ) (t : Icc (0:ℝ) T)
    (φ : SpaceTime → ℝ) (m v : SpaceTime → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let A : Op →L[ℝ] Op := -(adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
    let P := ContinuousLinearMap.id ℝ Op
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, m z = gradient (fun x => φ (z.1,x)) z.2 ∧ fderivWithin ℝ φ S z (1,v z) = 0) →
    (∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) v (t,x)) (V*μ) R) →
    (∀ j ≤ n, SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) m (t,x)) M R) →
    SpatialGevreySup (fun x => orderedDerivativeWithin S (d (n+1)) m (t,x))
      (((2:ℝ)^n*‖P‖*(‖A‖+1)*(12*R)*V*M)*μ) (2*(4*R)) := by
  intro S d A P hφ hv hm geo gv gm
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let J (f : SpaceTime → Space) (z : SpaceTime) := fderiv ℝ (fun y => f (z.1,y)) z.2
  have jv : ContDiffOn ℝ ∞ (J v) S := (spatialJacobian_time_jet hT v hv).1
  have jm : ContDiffOn ℝ ∞ (J m) S := (spatialJacobian_time_jet hT m hm).1
  let f (z : SpaceTime) := A (J v z) (m z)
  let g (z : SpaceTime) := J m z (v z)
  have a : ContDiffOn ℝ ∞ (A ∘ J v) S := A.contDiff.comp_contDiffOn jv
  have fsm : ContDiffOn ℝ ∞ f S := a.clm_apply hm
  have gsm : ContDiffOn ℝ ∞ g S := jm.clm_apply hv
  have rhs : EqOn (fun z => fderivWithin ℝ m S z (1,0)) (fun z => f z-g z) S := by
    intro z hz
    let L := fderivWithin ℝ m S z
    have dir : L (0,v z) = J m z (v z) :=
      (congrArg (fun K : Op => K (v z)) (fderiv_spaceSlice (hm.differentiableOn (by simp)) hz.1 z.2)).symm
    have law := seedPhaseNormal_closed_material hT hφ hv hm geo z hz
    change L (1,v z) = f z at law
    rw [show ((1:ℝ),v z) = (1,0)+(0,v z) by simp,map_add,dir] at law
    exact eq_sub_of_add_eq law
  have widen : R ≤ 4*R := by linarith
  have gu (j) (hj : j ≤ n) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (d j) (A ∘ J v) (t,x)) (‖A‖*(12*R*(V*μ))) (4*R) := by
    have eq (x : Space) := orderedDerivativeWithin_map hs jv A (d j) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    simp_rw [eq]
    have sm : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S (d j) (J v) (t,x)) :=
      contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs jv (d j)).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
    exact (spatialJacobian_time_sup_grade hT (mul_nonneg hV hμ) hR j t v hv (gv j hj)).postcomp sm A
  have gf := bilinear_time_uniform_sup P hT (by positivity : 0 ≤ 4*R) (by positivity) hM n t
    (A ∘ J v) m a hm gu (fun j hj => spatialGevreySup_mono hM hR le_rfl widen (gm j hj))
  have gg := bilinear_time_uniform_sup P hT (by positivity : 0 ≤ 4*R) (by positivity) (mul_nonneg hV hμ) n t
    (J m) v jm hv (fun j hj => spatialJacobian_time_sup_grade hT hM hR j t m hm (gm j hj))
    (fun j hj => spatialGevreySup_mono (mul_nonneg hV hμ) hR le_rfl widen (gv j hj))
  have bound := closedWord_sub_spatial_sup hT t (d n) f g fsm gsm gf gg
  have eq (x : Space) : orderedDerivativeWithin S (d (n+1)) m (t,x) =
      orderedDerivativeWithin S (d n) (fun z => f z-g z) (t,x) := by
    have h := orderedDerivativeWithin_slab_directional hT (d n) (1,0) hm
      (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    exact h.symm.trans (orderedDerivativeWithin_congr_eqOn rhs (d n) (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩))
  simp_rw [eq]
  convert bound using 1
  ring

end ChaplyginBlowup.Seed
