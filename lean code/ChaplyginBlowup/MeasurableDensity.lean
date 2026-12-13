import ChaplyginBlowup.MassInverse
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-! For jointly measurable densities, construct successive approximations in the separable space L² of spatial fields. -/
noncomputable section
open Filter Set MeasureTheory TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Helmholtz

private theorem measurable_by_dist {ι E : Type*} [MeasurableSpace ι] [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (F : ι → E)
    (hm : ∀ y, Measurable fun t => dist (F t) y) : Measurable F := by
  classical
  apply measurable_of_isOpen
  intro U hU
  choose r hr hsub using fun x : U => Metric.isOpen_iff.mp hU x.val x.property
  let B (x : U) := Metric.ball (x : E) (r x)
  have hcov : (⋃ x : U, B x) = U := by
    apply Subset.antisymm (iUnion_subset fun x => hsub x)
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨D,hD,he⟩ := isOpen_iUnion_countable B (fun _ => Metric.isOpen_ball)
  rw [← hcov, ← he, preimage_iUnion₂]
  exact MeasurableSet.biUnion hD (fun x _ => measurableSet_lt (hm x.val) measurable_const)

private theorem fixed_multiplier_measurable {ι : Type*} [MeasurableSpace ι] {a : ι → SmallCoefficient}
    {A : ι × Space → ℝ} (hA : Measurable A)
    (ha : ∀ t, ((a t).val : Space → ℝ) =ᵐ[volume] fun x => A (t,x)) (H : VelocityL2) :
    StronglyMeasurable (fun t => multiplyField (a t).val H) := by
  borelize (↥VelocityL2)
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  apply Measurable.stronglyMeasurable
  apply measurable_by_dist
  intro Y
  let f (p : ι × Space) := ‖A p • H p.2 - Y p.2‖^2
  have hf : Measurable f := ((hA.smul ((Lp.stronglyMeasurable H).measurable.comp measurable_snd)).sub
    ((Lp.stronglyMeasurable Y).measurable.comp measurable_snd)).norm.pow_const 2
  have he (t : ι) : dist (multiplyField (a t).val H) Y = Real.sqrt (∫ x, f (t,x)) := by
    let Z := multiplyField (a t).val H - Y
    change dist (multiplyField (a t).val H) Y = _
    rw [dist_eq_norm]
    change ‖Z‖ = _
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg Z)]
    congr 1
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (multiplyField (a t).val H) Y, multiplyField_ae (a t).val H, ha t] with x hz hm hx
    change ⟪Z x,Z x⟫ = _
    change Z x = _ at hz
    simp only [Pi.sub_apply] at hz
    rw [hz,hm,hx,real_inner_self_eq_norm_sq]
  simp_rw [he]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable.sqrt

set_option maxHeartbeats 800000 in
theorem measurable_multiply {ι : Type*} [MeasurableSpace ι] {τ : Measure ι}
    {a : ι → SmallCoefficient} {A : ι × Space → ℝ} (hA : Measurable A)
    (ha : ∀ t, ((a t).val : Space → ℝ) =ᵐ[volume] fun x => A (t,x))
    {G : ι → VelocityL2} (hG : AEStronglyMeasurable G τ) :
    AEStronglyMeasurable (fun t => multiplyField (a t).val (G t)) τ := by
  borelize (↥VelocityL2)
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let F (p : VelocityL2 × ι) := multiplyField (a p.2).val p.1
  let k (t : ι) : VelocityL2 × ι := (G t,t)
  have hpair : StronglyMeasurable F := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (v : VelocityL2) (t : ι) => multiplyField (a t).val v)
    (fun t => (multiplyField (a t).val).continuous) (fixed_multiplier_measurable hA ha)
  have hk : AEMeasurable k τ := hG.aemeasurable.prodMk aemeasurable_id
  change AEStronglyMeasurable (F ∘ k) τ
  exact (hpair.measurable.comp_aemeasurable hk).aestronglyMeasurable

def iterateMap (a : SmallCoefficient) (H G : VelocityL2) : VelocityL2 :=
  projection volume (H + multiplyField a.val (H-G))

private theorem contracting_iteration (a : SmallCoefficient) (H : VelocityL2) :
    ContractingWith (1/2) (iterateMap a H) := by
  have hmul : ‖multiplyField a.val‖ ≤ 1/2 := (multiplyField_bound _).trans a.property
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro G J
  have he : iterateMap a H G - iterateMap a H J = projection volume (multiplyField a.val (J-G)) := by
    simp only [iterateMap, map_sub, map_add]
    abel
  rw [dist_eq_norm, he, dist_eq_norm]
  calc
    _ ≤ ‖multiplyField a.val (J-G)‖ := projection_bound _
    _ ≤ ‖multiplyField a.val‖ * ‖J-G‖ := (multiplyField a.val).le_opNorm _
    _ ≤ (1/2 : ℝ) * ‖J-G‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    _ = _ := by rw [norm_sub_rev]; norm_num

/-- The same iterates are strongly measurable in time and converge in L² at each time to the solution of the normalized equation. -/
theorem normalized_iteration {ι : Type*} [MeasurableSpace ι] {τ : Measure ι}
    {a : ι → SmallCoefficient} {A : ι × Space → ℝ} (hA : Measurable A)
    (ha : ∀ t, ((a t).val : Space → ℝ) =ᵐ[volume] fun x => A (t,x))
    {H : ι → VelocityL2} (hH : AEStronglyMeasurable H τ) :
    (∀ n : ℕ, AEStronglyMeasurable (fun t => (iterateMap (a t) (H t))^[n] 0) τ) ∧
    ∀ t, Tendsto (fun n : ℕ => (iterateMap (a t) (H t))^[n] 0) atTop
      (𝓝 (normalizedProjection (a t) (H t))) := by
  let F (t : ι) := iterateMap (a t) (H t)
  let v (n : ℕ) (t : ι) := (F t)^[n] 0
  have hv (n : ℕ) : AEStronglyMeasurable (v n) τ := by
    induction n with
    | zero => exact aestronglyMeasurable_const
    | succ n ih =>
      have step := (projection volume).continuous.comp_aestronglyMeasurable
        (hH.add (measurable_multiply hA ha (hH.sub ih)))
      simpa only [v, Function.iterate_succ_apply', F, iterateMap, Pi.add_apply, Pi.sub_apply] using step
  have ht (t : ι) : Tendsto (fun n => v n t) atTop (𝓝 (normalizedProjection (a t) (H t))) := by
    let hc := contracting_iteration (a t) (H t)
    have hfix : Function.IsFixedPt (F t) (normalizedProjection (a t) (H t)) :=
      (normalized_equation (a t) (H t)).symm
    rw [hc.fixedPoint_unique hfix]
    exact hc.tendsto_iterate_fixedPoint 0
  exact ⟨hv,ht⟩

/-- A jointly measurable representative of the density gives a strongly measurable gradient even if the density has nonseparable range in L∞. -/
theorem measurable_normalized_gradient {ι : Type*} [MeasurableSpace ι] {τ : Measure ι}
    {a : ι → SmallCoefficient} {A : ι × Space → ℝ} (hA : Measurable A)
    (ha : ∀ t, ((a t).val : Space → ℝ) =ᵐ[volume] fun x => A (t,x))
    {H : ι → VelocityL2} (hH : AEStronglyMeasurable H τ) :
    AEStronglyMeasurable (fun t => normalizedProjection (a t) (H t)) τ := by
  obtain ⟨hv,ht⟩ := normalized_iteration hA ha hH
  exact aestronglyMeasurable_of_tendsto_ae _ hv (Eventually.of_forall ht)

end ChaplyginBlowup.Helmholtz
