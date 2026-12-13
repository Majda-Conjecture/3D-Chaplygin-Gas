import ChaplyginBlowup.SobolevCompactSliceJets

/-! Spatial derivatives of the actual physical slices of a smooth field
are jointly smooth on the closed time slab, including both faces. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff Pointwise

namespace ChaplyginBlowup.Acoustic

private theorem closedSlab_spatialSlice_iteratedFDeriv_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {v : SpaceTime → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ v S → ∀ (t : Icc (0:ℝ) T) (x : Space) (m : ℕ),
      iteratedFDeriv ℝ m (fun y : Space => v (t,y)) x =
        (iteratedFDerivWithin ℝ m v S (t,x)).compContinuousLinearMap (fun _ => inr ℝ ℝ Space) := by
  intro S hv t x m
  let a : SpaceTime := (t,0)
  let A := (fun z : SpaceTime => a+z) ⁻¹' S
  let J := inr ℝ ℝ Space
  have hA : A = Icc (-(t:ℝ)) (T-t) ×ˢ (univ : Set Space) := by
    ext z
    rcases z with ⟨s,y⟩
    change (((t:ℝ)+s,y) : SpaceTime) ∈ S ↔ (s,y) ∈ Icc (-(t:ℝ)) (T-t) ×ˢ (univ : Set Space)
    simp only [S,mem_prod,mem_univ,and_true,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hPre : J ⁻¹' A = univ := by
    ext y
    change a+J y ∈ S ↔ y ∈ (univ : Set Space)
    simp [a,J,S,t.property]
  have hImage : a+ᵥ A = S := by
    change (fun z : SpaceTime => a+z) '' ((fun z : SpaceTime => a+z) ⁻¹' S) = S
    exact image_preimage_eq _ (fun y => ⟨y-a,by abel⟩)
  have hDA : UniqueDiffOn ℝ A := hA.symm ▸
    (uniqueDiffOn_Icc (show -(t:ℝ) < T-t by linarith only [hT])).prod uniqueDiffOn_univ
  have hDJ : UniqueDiffOn ℝ (J ⁻¹' A) := hPre.symm ▸ uniqueDiffOn_univ
  have hc : ContDiffOn ℝ ∞ (fun z : SpaceTime => v (a+z)) A :=
    hv.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have hx : J x ∈ A := by
    change x ∈ J ⁻¹' A
    rw [hPre]
    exact mem_univ x
  have h := J.iteratedFDerivWithin_comp_right hc hDA hDJ hx
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  have hComp : (fun z : SpaceTime => v (a+z)) ∘ J = fun y : Space => v (t,y) := by
    funext y
    change v (a+J y) = v (t,y)
    simp [a,J]
  rw [hPre,iteratedFDerivWithin_univ,iteratedFDerivWithin_comp_add_left,hImage,hComp] at h
  simpa only [J,a,S,inr_apply,Prod.mk_add_mk,add_zero,zero_add] using h

set_option maxHeartbeats 8000000 in
theorem closedSlab_spatialSlice_iteratedFDeriv_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {v : SpaceTime → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ v S → ∀ m : ℕ,
      ContDiffOn ℝ ∞ (fun z : SpaceTime => iteratedFDeriv ℝ m (fun x => v (z.1,x)) z.2) S := by
  intro S hv m
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hDeriv (n : ℕ) : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ n v S) S := by
    induction n with
    | zero =>
      rw [iteratedFDerivWithin_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ SpaceTime E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hv
    | succ n hn =>
      rw [iteratedFDerivWithin_succ_eq_comp_left]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => SpaceTime) E).symm
        |>.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hn.fderivWithin hS (m := ∞) (by simp))
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := E) (fun _ : Fin m => inr ℝ ℝ Space)
  apply (L.contDiff.comp_contDiffOn (hDeriv m)).congr
  rintro ⟨t,x⟩ hx
  exact closedSlab_spatialSlice_iteratedFDeriv_eq hT hv ⟨t,hx.1⟩ x m

end ChaplyginBlowup.Acoustic
