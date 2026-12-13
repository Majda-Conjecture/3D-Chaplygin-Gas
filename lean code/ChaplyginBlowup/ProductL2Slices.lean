import ChaplyginBlowup.L2BochnerFubini
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Joint and iterated genuine (L²) on a product measure. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

set_option maxHeartbeats 1000000

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] [IsSeparable ν]

abbrev JointL2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (E : Type*) [NormedAddCommGroup E] (μ : Measure α) (ν : Measure β) :=
  Lp E 2 (μ.prod ν)

abbrev IteratedL2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (E : Type*) [NormedAddCommGroup E] (μ : Measure α) (ν : Measure β) :=
  Lp (Lp E 2 ν) 2 μ

private def productSlicesToLp (f : JointL2 E μ ν) : IteratedL2 E μ ν :=
  (l2Slice_energy (Lp.memLp f)).1.toLp (l2Slice ν (f : α × β → E))

omit [CompleteSpace E] in
private theorem productSlicesToLp_ae (f : JointL2 E μ ν) :
    ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, productSlicesToLp f t x = f (t, x) := by
  have ht := (l2Slice_energy (Lp.memLp f)).1.coeFn_toLp
  change (productSlicesToLp f : α → Lp E 2 ν) =ᵐ[μ] l2Slice ν f at ht
  filter_upwards [ht, l2Slice_ae (Lp.memLp f)] with t ht htf
  exact ht ▸ htf

omit [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [SFinite μ] [SFinite ν] [IsSeparable ν] in
private theorem eq_of_ae_ae {u v : IteratedL2 E μ ν}
    (h : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, u t x = v t x) : u = v :=
  Lp.ext (h.mono fun _ he => Lp.ext he)

private theorem norm_L2_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private def productSlicesLinear : JointL2 E μ ν →ₗᵢ[ℝ] IteratedL2 E μ ν where
  toFun := productSlicesToLp
  map_add' f g := by
    change productSlicesToLp (f + g) = productSlicesToLp f + productSlicesToLp g
    apply eq_of_ae_ae
    filter_upwards [productSlicesToLp_ae (f + g), productSlicesToLp_ae f, productSlicesToLp_ae g,
      Lp.coeFn_add (productSlicesToLp f) (productSlicesToLp g),
      Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_add f g)] with t hfg hf hg hsum hsum'
    change (productSlicesToLp f + productSlicesToLp g) t = productSlicesToLp f t + productSlicesToLp g t at hsum
    rw [hsum]
    filter_upwards [hfg, hf, hg, hsum', Lp.coeFn_add (productSlicesToLp f t) (productSlicesToLp g t)]
      with x hfgx hfx hgx hsumx hx
    change (f + g) (t, x) = f (t, x) + g (t, x) at hsumx
    change (productSlicesToLp f t + productSlicesToLp g t) x =
      productSlicesToLp f t x + productSlicesToLp g t x at hx
    rw [hfgx, hsumx, hx, hfx, hgx]
  map_smul' k f := by
    change productSlicesToLp (k • f) = k • productSlicesToLp f
    apply eq_of_ae_ae
    filter_upwards [productSlicesToLp_ae (k • f), productSlicesToLp_ae f,
      Lp.coeFn_smul k (productSlicesToLp f), Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_smul k f)]
      with t hkf hf hscale hscale'
    change (k • productSlicesToLp f) t = k • productSlicesToLp f t at hscale
    rw [hscale]
    filter_upwards [hkf, hf, hscale', Lp.coeFn_smul k (productSlicesToLp f t)] with x hkfx hfx hscalex hx
    change (k • f) (t, x) = k • f (t, x) at hscalex
    change (k • productSlicesToLp f t) x = k • productSlicesToLp f t x at hx
    rw [hkfx, hscalex, hx, hfx]
  norm_map' f := by
    change ‖productSlicesToLp f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_L2_sq (productSlicesToLp f), norm_L2_sq f]
    calc
      _ = ∫ t, ‖l2Slice ν (f : α × β → E) t‖ ^ 2 ∂μ :=
        integral_congr_ae ((l2Slice_energy (Lp.memLp f)).1.coeFn_toLp.mono
          fun t ht => congrArg (fun a : Lp E 2 ν => ‖a‖ ^ 2) ht)
      _ = _ := (l2Slice_energy (Lp.memLp f)).2

omit [CompleteSpace E] in
private theorem productSlices_mem_range_of_representative {u : IteratedL2 E μ ν} {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hRep : ∀ᵐ a ∂μ, (fun b => f (a,b)) =ᵐ[ν] u a) :
    u ∈ Set.range (productSlicesLinear (E := E) (μ := μ) (ν := ν)) := by
  have hI (a : α) : Integrable (fun b : β => ‖u a b‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (u a)).1).mp (Lp.memLp (u a))
  have hIu : Integrable (fun a => ‖u a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)
  have hm : AEStronglyMeasurable (fun z => ‖f z‖ ^ 2) (μ.prod ν) :=
    (continuous_pow 2).comp_aestronglyMeasurable hf.norm
  have hfLp : MemLp f 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq_norm hf).mpr
    refine (integrable_prod_iff hm).mpr ⟨?_,?_⟩
    · filter_upwards [hRep] with a ha
      exact (hI a).congr (ha.symm.mono fun b hb => congrArg (fun z : E => ‖z‖ ^ 2) hb)
    · apply hIu.congr
      filter_upwards [hRep] with a ha
      rw [norm_L2_sq]
      apply integral_congr_ae
      filter_upwards [ha] with b hb
      change f (a,b) = u a b at hb
      rw [hb,Real.norm_of_nonneg (sq_nonneg _)]
  let g := hfLp.toLp f
  refine ⟨g,eq_of_ae_ae ?_⟩
  filter_upwards [productSlicesToLp_ae g,hRep,Measure.ae_ae_eq_curry_of_prod hfLp.coeFn_toLp]
    with a ha hR hg
  filter_upwards [ha,hR,hg] with b hab hR hg
  exact hab.trans (hg.trans hR)

set_option maxHeartbeats 2500000 in
private theorem productSlicesLinear_surjective :
    Function.Surjective (productSlicesLinear (E := E) (μ := μ) (ν := ν)) := by
  let L := productSlicesLinear (E := E) (μ := μ) (ν := ν)
  have hClosed : IsClosed (Set.range L) := L.isometry.isClosedEmbedding.isClosed_range
  refine Lp.induction ENNReal.ofNat_ne_top (· ∈ Set.range L) ?_ ?_ hClosed
  · intro c s hs hμs
    change indicatorConstLp 2 hs hμs.ne c ∈ Set.range L
    let f := (Prod.fst ⁻¹' s).indicator ((c : β → E) ∘ Prod.snd)
    have hf : AEStronglyMeasurable f (μ.prod ν) := (Lp.aestronglyMeasurable c).comp_snd.indicator (measurable_fst hs)
    apply productSlices_mem_range_of_representative hf
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c)] with a ha
    by_cases h : a ∈ s
    · filter_upwards with b
      change f (a,b) = indicatorConstLp 2 hs hμs.ne c a b
      have hab : (a,b) ∈ Prod.fst ⁻¹' s := h
      rw [ha,indicator_of_mem h,show f (a,b) = c b from indicator_of_mem hab _]
    · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := ν)] with b hb
      change (0 : Lp E 2 ν) b = (0 : E) at hb
      change f (a,b) = indicatorConstLp 2 hs hμs.ne c a b
      have hab : (a,b) ∉ Prod.fst ⁻¹' s := h
      rw [ha,indicator_of_notMem h,show f (a,b) = 0 from indicator_of_notMem hab _,hb]

  · intro _ _ _ _ _ hf hg
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨a+b,by rw [map_add,ha,hb]⟩

/-- Actual product slicing in either order is a surjective linear isometry. -/
def productL2Slices : JointL2 E μ ν ≃ₗᵢ[ℝ] IteratedL2 E μ ν :=
  LinearIsometryEquiv.ofSurjective productSlicesLinear productSlicesLinear_surjective

theorem productL2Slices_ae (f : JointL2 E μ ν) :
    ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, productL2Slices f a b = f (a,b) :=
  productSlicesToLp_ae f

end ChaplyginBlowup
