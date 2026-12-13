import ChaplyginBlowup.ProductL2Slices
import ChaplyginBlowup.SlabL2Slices
import ChaplyginBlowup.SpatialWeakDerivative
import ChaplyginBlowup.LagrangianFlowSpatial

/-! Exchanging the time and space order of integration through the joint L² class. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

/-- The two product orders are identified by the actual transposition isometry. -/
def productL2Swap : JointL2 E μ ν ≃ₗᵢ[ℝ] JointL2 E ν μ := by
  let A := Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ Prod.swap
    (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  let B := Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ Prod.swap
    (Measure.measurePreserving_swap (μ := μ) (ν := ν))
  refine LinearIsometryEquiv.ofSurjective A (fun y => ⟨B y,Lp.ext ?_⟩)
  have hU := Lp.coeFn_compMeasurePreserving (B y) (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  have hV := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving y (Measure.measurePreserving_swap (μ := μ) (ν := ν)))
  filter_upwards [hU,hV] with z hz hw
  change A (B y) z = B y z.swap at hz
  change B y z.swap = y z.swap.swap at hw
  exact hz.trans hw

theorem productL2Swap_ae (f : JointL2 E μ ν) :
    (productL2Swap f : β × α → E) =ᵐ[ν.prod μ] f ∘ Prod.swap :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_swap (μ := ν) (ν := μ))

omit [NormedSpace ℝ E] [SFinite μ] in
/-- Reconstruct product almost-everywhere equality from actual strongly
measurable joint representatives. -/
theorem ae_eq_of_ae_ae_eq [TopologicalSpace.SeparableSpace E] {f g : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f (a,b) = g (a,b)) : f =ᵐ[μ.prod ν] g := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ : SecondCountableTopology E := inferInstance
  refine hf.ae_eq_mk.trans (EventuallyEq.trans ?_ hg.ae_eq_mk.symm)
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable)).mpr
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hf.ae_eq_mk,
    Measure.ae_ae_eq_curry_of_prod hg.ae_eq_mk,h] with a hFa hGa ha
  filter_upwards [hFa,hGa,ha] with b hFb hGb hb
  exact hFb.symm.trans (hb.trans hGb)

namespace TimeSobolev

/-- The joint slab field, grouped as spatial points with time L² values. -/
def slabSpatialSlices (T : ℝ) :
    TimeL2 T SpatialL2 ≃ₗᵢ[ℝ] HilbertSpatialL2 (TimeL2 T Space) :=
  (slabL2Slices T).symm.trans (productL2Swap.trans productL2Slices)

theorem slabSpatialSlices_ae {T : ℝ} (f : SlabFields T) :
    ∀ᵐ a ∂(volume : Measure Space), ∀ᵐ t ∂timeMeasure T,
      slabSpatialSlices T (slabL2Slices T f) a t = f (t,a) := by
  have h := productL2Slices_ae (productL2Swap f)
  filter_upwards [h, Measure.ae_ae_of_ae_prod (productL2Swap_ae f)] with a ha hb
  filter_upwards [ha,hb] with t hta htb
  change productL2Swap f (a,t) = f (t,a) at htb
  simpa only [slabSpatialSlices,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
    using hta.trans htb

end TimeSobolev
end ChaplyginBlowup
