import ChaplyginBlowup.EulerFinitePropagation
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! All spatial slice derivatives of the smooth solution are continuous
up to the one-sided initial face. This is used with common compact support. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff Pointwise

namespace ChaplyginBlowup.Sobolev

open Acoustic

set_option maxHeartbeats 3800000 in
theorem spatialSlice_iteratedFDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : SpaceTime → E}
    (hf : ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ (univ : Set Space))) (m : ℕ)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : Space) :
    iteratedFDeriv ℝ m (fun y : Space => f (t,y)) x =
      (iteratedFDerivWithin ℝ m f (Ico 0 T ×ˢ (univ : Set Space)) (t,x)).compContinuousLinearMap
        (fun _ => inr ℝ ℝ Space) := by
  let S := Ico (0:ℝ) T ×ˢ (univ : Set Space)
  let a : SpaceTime := (t,0)
  let A := (fun z : SpaceTime => a+z) ⁻¹' S
  let J := inr ℝ ℝ Space
  have hA : A = Ico (-t) (T-t) ×ˢ (univ : Set Space) := by
    ext z
    rcases z with ⟨s,y⟩
    change ((t+s,y) : SpaceTime) ∈ S ↔ (s,y) ∈ Ico (-t) (T-t) ×ˢ (univ : Set Space)
    simp only [S,mem_prod,mem_univ,and_true,mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hPre : J ⁻¹' A = univ := by
    ext y
    change a + J y ∈ S ↔ y ∈ (univ : Set Space)
    simp [a,J,S,ht]
  have hT : a +ᵥ A = S := by
    change (fun z : SpaceTime => a+z) '' ((fun z : SpaceTime => a+z) ⁻¹' S) = S
    exact image_preimage_eq _ (fun y => ⟨y-a,by abel⟩)
  have hDA : UniqueDiffOn ℝ A := hA.symm ▸ (uniqueDiffOn_Ico _ _).prod uniqueDiffOn_univ
  have hDJ : UniqueDiffOn ℝ (J ⁻¹' A) := hPre.symm ▸ uniqueDiffOn_univ
  have hc : ContDiffOn ℝ ∞ (fun z : SpaceTime => f (a+z)) A :=
    hf.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun _ hz => hz)
  have hx : J x ∈ A := by
    change x ∈ J ⁻¹' A
    rw [hPre]
    exact mem_univ _
  have h := J.iteratedFDerivWithin_comp_right hc hDA hDJ hx
    (ENat.natCast_le_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) m)
  have hComp : (fun z : SpaceTime => f (a+z)) ∘ J = fun y : Space => f (t,y) := by
    funext y
    change f (a+J y) = f (t,y)
    simp [a,J]
  rw [hPre,iteratedFDerivWithin_univ,iteratedFDerivWithin_comp_add_left,hT,hComp] at h
  simpa only [J,a,S,inr_apply,Prod.mk_add_mk,add_zero,zero_add] using h

private theorem iteratedFDerivWithin_smooth
    {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set G} (hS : UniqueDiffOn ℝ S)
    {f : G → E} (hf : ContDiffOn ℝ ∞ f S) (m : ℕ) :
    ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ m f S) S := by
  induction m with
  | zero =>
    rw [iteratedFDerivWithin_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ G E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hf
  | succ m hm =>
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => G) E).symm
      |>.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hm.fderivWithin hS (m := ∞) (by simp))

theorem contDiffOn_spatialSlice_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {f : SpaceTime → E} (hf : ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ (univ : Set Space))) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun z : SpaceTime => iteratedFDeriv ℝ m (fun x => f (z.1,x)) z.2)
      (Ico 0 T ×ˢ (univ : Set Space)) := by
  let S := Ico (0:ℝ) T ×ˢ (univ : Set Space)
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := E)
    (fun _ : Fin m => inr ℝ ℝ Space)
  apply (L.contDiff.comp_contDiffOn
    (iteratedFDerivWithin_smooth ((uniqueDiffOn_Ico _ _).prod uniqueDiffOn_univ) hf m)).congr
  rintro ⟨t,x⟩ htx
  exact spatialSlice_iteratedFDeriv_eq hf m htx.1 x

end ChaplyginBlowup.Sobolev
