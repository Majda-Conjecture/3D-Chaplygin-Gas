import ChaplyginBlowup.Helmholtz
import ChaplyginBlowup.SoundEnergyReflection
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Reflect the actual test gradients and use orthogonal projection
uniqueness in the original mass Hilbert space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Helmholtz

theorem measurePreserving_withDensity_of_ae_comp_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : α → α} (h : MeasurePreserving r μ μ)
    {d : α → ℝ≥0∞} (hd : Measurable d) (hD : ∀ᵐ x ∂μ, d (r x) = d x) :
    MeasurePreserving r (μ.withDensity d) (μ.withDensity d) := by
  have hr := h.measurable
  refine ⟨hr,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hr hs,withDensity_apply _ (hr hs),withDensity_apply _ hs,
    ← lintegral_indicator (hr hs),← lintegral_indicator hs]
  have hMap := lintegral_map (μ := μ) (hd.indicator hs) hr
  rw [h.map_eq] at hMap
  refine (lintegral_congr_ae ?_).trans hMap.symm
  filter_upwards [hD] with x hDx
  by_cases hx : r x ∈ s
  · have hx' : x ∈ r ⁻¹' s := hx
    rw [indicator_of_mem hx',indicator_of_mem hx]
    exact hDx.symm
  · have hx' : x ∉ r ⁻¹' s := hx
    rw [indicator_of_notMem hx',indicator_of_notMem hx]

theorem measurePreserving_neg_massMeasure {ρ : Space → ℝ}
    (hρ : Measurable ρ) (hEven : ∀ x, ρ (-x) = ρ x) :
    MeasurePreserving (fun x : Space => -x) (massMeasure ρ) (massMeasure ρ) :=
  measurePreserving_withDensity_of_ae_comp_eq (Measure.measurePreserving_neg volume)
    (ENNReal.measurable_ofReal.comp hρ) (Eventually.of_forall fun x => congrArg ENNReal.ofReal (hEven x))

def originReflectFields {μ : Measure Space}
    (h : MeasurePreserving (fun x : Space => -x) μ μ) : Fields μ →ₗᵢ[ℝ] Fields μ :=
  (LinearIsometryEquiv.neg ℝ).toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ (E := Space) (p := (2:ℝ≥0∞)) ℝ (fun x : Space => -x) h)

theorem originReflectFields_ae {μ : Measure Space}
    (h : MeasurePreserving (fun x : Space => -x) μ μ) (u : Fields μ) :
    (originReflectFields h u : Space → Space) =ᵐ[μ] fun x => -u (-x) := by
  let w := Lp.compMeasurePreserving (fun x : Space => -x) h u
  change ((-w : Fields μ) : Space → Space) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_neg w,Lp.coeFn_compMeasurePreserving u h] with x hx hy
  exact hx.trans (congrArg Neg.neg hy)

theorem gradient_comp_originReflection (φ : Space → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : Space) :
    gradient (fun y => φ (-y)) x = -gradient φ (-x) := by
  let L := fderiv ℝ φ (-x)
  have hφD : HasFDerivAt φ L (-x) := (hφ.differentiable (by simp) (-x)).hasFDerivAt
  have hD := hφD.comp x (hasFDerivAt_id x).neg
  have hL : L.comp (-(ContinuousLinearMap.id ℝ Space)) = -L := by
    ext1 y
    simp only [comp_apply,neg_apply,id_apply,map_neg]
  change HasFDerivAt (fun y => φ (-y)) (L.comp (-(ContinuousLinearMap.id ℝ Space))) x at hD
  change (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ (fun y => φ (-y)) x) =
    -(InnerProductSpace.toDual ℝ Space).symm L
  rw [hD.fderiv,hL,map_neg]

private theorem originReflect_testGradient {μ : Measure Space}
    (h : MeasurePreserving (fun x : Space => -x) μ μ) {u : Fields μ} (hu : u ∈ testGradients μ) :
    originReflectFields h u ∈ testGradients μ := by
  obtain ⟨φ,hφ,hSupport,hRep⟩ := hu
  have hs : HasCompactSupport (fun x : Space => φ (-x)) :=
    hSupport.comp_homeomorph (Homeomorph.neg Space)
  refine ⟨fun x => φ (-x),hφ.comp contDiff_neg,hs,?_⟩
  filter_upwards [originReflectFields_ae h u,h.quasiMeasurePreserving.ae_eq_comp hRep] with x hr hx
  exact hr.trans ((congrArg Neg.neg hx).trans (gradient_comp_originReflection φ hφ x).symm)

theorem originReflectFields_involutive {μ : Measure Space}
    (h : MeasurePreserving (fun x : Space => -x) μ μ) : Function.Involutive (originReflectFields h) := by
  intro u
  apply Lp.ext
  filter_upwards [originReflectFields_ae h (originReflectFields h u),
    h.quasiMeasurePreserving.ae_eq_comp (originReflectFields_ae h u)] with x hx hy
  change originReflectFields h (originReflectFields h u) x = -(originReflectFields h u (-x)) at hx
  change originReflectFields h u (-x) = -u (-(-x)) at hy
  simp only [hx,hy,neg_neg]

set_option maxHeartbeats 10000000 in
theorem originReflectFields_commutes_projection {μ : Measure Space}
    (h : MeasurePreserving (fun x : Space => -x) μ μ) (u : Fields μ) :
    originReflectFields h (projection μ u) = projection μ (originReflectFields h u) := by
  let R := originReflectFields h
  let K := gradientSpace μ
  let S := Submodule.span ℝ (testGradients μ)
  have hSpan : S.map R.toLinearMap ≤ S := by
    rw [show S = Submodule.span ℝ (testGradients μ) from rfl,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.subset_span (originReflect_testGradient h hx)
  have hGrad : K.map R.toLinearMap ≤ K :=
    (S.topologicalClosure_map R.toContinuousLinearMap).trans (Submodule.topologicalClosure_mono hSpan)
  have hMap : K.map R.toLinearMap = K := by
    apply le_antisymm hGrad
    intro v hv
    exact ⟨R v,hGrad ⟨v,hv,rfl⟩,originReflectFields_involutive h v⟩
  let : (K.map R.toLinearMap).HasOrthogonalProjection := by rw [hMap]; infer_instance
  change R (K.starProjection u) = K.starProjection (R u)
  have hCompare := R.map_starProjection K u
  simpa only [hMap] using hCompare

theorem originReflectFields_mem_gradientSpace {μ : Measure Space}
    (h : MeasurePreserving (fun x : Space => -x) μ μ)
    {g : Fields μ} (hg : g ∈ gradientSpace μ) :
    originReflectFields h g ∈ gradientSpace μ := by
  have hp : g = projection μ g :=
    (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := g) hg (by simp)).symm
  rw [hp,originReflectFields_commutes_projection]
  exact projection_mem _

end ChaplyginBlowup.Helmholtz
