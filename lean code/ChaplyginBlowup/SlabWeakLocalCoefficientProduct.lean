import ChaplyginBlowup.SpatialWeakLocalProduct
import ChaplyginBlowup.SlabSpatialWeakDerivative
import ChaplyginBlowup.PiolaSlabCommutator

/-! Weak product rule for the actual label-slab fields. The coefficient
may be unbounded in space at the top order, and all integrability is in the
original time-then-space measure. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

def slabProductMemLp {T : ℝ} (A : SpaceTime → Space →L[ℝ] Space) (u : spaceFirstL2 T) : Prop :=
  MemLp (fun z => A z ((spaceFirstSlabEquiv T).symm u z)) 2 (labelSlabMeasure T)

def slabProduct {T : ℝ} (A : SpaceTime → Space →L[ℝ] Space) (u : spaceFirstL2 T)
    (h : slabProductMemLp A u) : spaceFirstL2 T :=
  spaceFirstSlabEquiv T (h.toLp _)

theorem slabProduct_slices_ae {T : ℝ} (A : SpaceTime → Space →L[ℝ] Space)
    (u : spaceFirstL2 T) (h : slabProductMemLp A u) :
    let P := (slabSpatialSlices T).symm
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      P (slabProduct A u h) t x = A (t,x) (P u t x) := by
  intro P
  let f := (spaceFirstSlabEquiv T).symm u
  let g : SlabFields T := h.toLp _
  have hu : P u = slabL2Slices T f := by
    rw [← (spaceFirstSlabEquiv T).apply_symm_apply u]
    change (slabSpatialSlices T).symm (slabSpatialSlices T (slabL2Slices T f)) = _
    exact (slabSpatialSlices T).symm_apply_apply _
  have hg : P (slabProduct A u h) = slabL2Slices T g := (slabSpatialSlices T).symm_apply_apply _
  rw [hu,hg]
  have hval : (g : SpaceTime → Space) =ᵐ[labelSlabMeasure T] fun z => A z (f z) :=
    MemLp.coeFn_toLp h
  filter_upwards [slabL2Slices_ae g,slabL2Slices_ae f,Measure.ae_ae_of_ae_prod hval]
    with t hg hf hp
  filter_upwards [hg,hf,hp] with x hx hv hw
  rw [hx,hv]
  exact hw

theorem slabProductMemLp_of_bounded {T : ℝ} {A : SpaceTime → Space →L[ℝ] Space}
    (hA : MemLp A ∞ (labelSlabMeasure T)) (u : spaceFirstL2 T) : slabProductMemLp A u :=
  (Lp.memLp (boundedL2Multiplier hA ((spaceFirstSlabEquiv T).symm u))).ae_eq
    (boundedL2Multiplier_ae hA _)

theorem slabProduct_eq_bounded {T : ℝ} {A : SpaceTime → Space →L[ℝ] Space}
    (hA : MemLp A ∞ (labelSlabMeasure T)) (u : spaceFirstL2 T) (h : slabProductMemLp A u) :
    slabProduct A u h = spaceFirstSlabMultiplier hA u := by
  change spaceFirstSlabEquiv T (h.toLp _) =
    spaceFirstSlabEquiv T (boundedL2Multiplier hA ((spaceFirstSlabEquiv T).symm u))
  apply congrArg (spaceFirstSlabEquiv T)
  exact Lp.ext ((MemLp.coeFn_toLp h).trans (EventuallyEq.symm (boundedL2Multiplier_ae hA _)))

set_option maxHeartbeats 7000000 in
theorem isSpatialWeakDerivative_slabProduct {T : ℝ} {e : Space}
    {A A₁ : SpaceTime → Space →L[ℝ] Space}
    (hA : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => A (t,x)))
    (hA₁ : ∀ t ∈ Ioo 0 T, ∀ x, A₁ (t,x) = fderiv ℝ (fun y => A (t,y)) x e)
    {u w : spaceFirstL2 T} (hw : IsSpatialWeakDerivative e u w)
    (hAu : slabProductMemLp A u) (hAw : slabProductMemLp A w) (hA₁u : slabProductMemLp A₁ u) :
    IsSpatialWeakDerivative e (slabProduct A u hAu)
      (slabProduct A w hAw + slabProduct A₁ u hA₁u) := by
  let P := (slabSpatialSlices T).symm
  have hWeak : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (P u t) (P w t) := by
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [P,LinearIsometryEquiv.apply_symm_apply] using hw
  let a := P (slabProduct A u hAu)
  let b := P (slabProduct A w hAw)
  let c := P (slabProduct A₁ u hA₁u)
  have hInterior : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
    rw [timeMeasure, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hSl : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (a t) ((b+c) t) := by
    filter_upwards [hWeak,hInterior,slabProduct_slices_ae A u hAu,
      slabProduct_slices_ae A w hAw,slabProduct_slices_ae A₁ u hA₁u,Lp.coeFn_add b c]
      with t hwt ht ha hb hc hadd
    let C (x : Space) := A (t,x)
    have hc₁ : (c t : Space → Space) =ᵐ[volume] fun x => fderiv ℝ C x e (P u t x) :=
      hc.mono fun x hx => hx.trans (congrArg (fun L : Space →L[ℝ] Space => L (P u t x)) (hA₁ t ht x))
    have ha₂ := (Lp.memLp (a t)).ae_eq ha
    have hb₂ := (Lp.memLp (b t)).ae_eq hb
    have hc₂ := (Lp.memLp (c t)).ae_eq hc₁
    have haVal : a t = ha₂.toLp _ := Lp.ext (EventuallyEq.trans ha (EventuallyEq.symm (MemLp.coeFn_toLp ha₂)))
    have hbVal : b t = hb₂.toLp _ := Lp.ext (EventuallyEq.trans hb (EventuallyEq.symm (MemLp.coeFn_toLp hb₂)))
    have hcVal : c t = hc₂.toLp _ := Lp.ext (EventuallyEq.trans hc₁ (EventuallyEq.symm (MemLp.coeFn_toLp hc₂)))
    rw [show (b+c) t = b t+c t from hadd,haVal,hbVal,hcVal]
    exact hwt.local_coefficient (hA t ht) ha₂ hb₂ hc₂
  have hResult := isSpatialWeakDerivative_slabSpatialSlices hSl
  simpa only [a,b,c,P,map_add,LinearIsometryEquiv.apply_symm_apply] using hResult

end ChaplyginBlowup.TimeSobolev
