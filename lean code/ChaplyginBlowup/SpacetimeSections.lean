import ChaplyginBlowup.MassInverse
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! A jointly measurable source F(t, x) with spatial slices in L² for almost every t defines a measurable L²-valued function of time.
Its values may be changed on a null set of times. -/
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Helmholtz

theorem measurable_by_dist {ι E : Type*} [MeasurableSpace ι] [MetricSpace E]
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


theorem stronglyMeasurable_velocity_sections {ι : Type*} [MeasurableSpace ι]
    (H : ι → VelocityL2) {F : ι × Space → Space} (hF : StronglyMeasurable F)
    (he : ∀ t, (H t : Space → Space) =ᵐ[volume] fun x => F (t,x)) : StronglyMeasurable H := by
  borelize (↥VelocityL2)
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  apply Measurable.stronglyMeasurable
  apply measurable_by_dist
  intro Y
  let f (p : ι × Space) := ‖F p - Y p.2‖^2
  have hf : Measurable f := (hF.measurable.sub ((Lp.stronglyMeasurable Y).measurable.comp measurable_snd)).norm.pow_const 2
  have hdist (t : ι) : dist (H t) Y = Real.sqrt (∫ x, f (t,x)) := by
    rw [dist_eq_norm]
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (H t - Y))]
    congr 1
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (H t) Y,he t] with x hx hrep
    change ⟪(H t - Y) x,(H t - Y) x⟫ = _
    simp only [Pi.sub_apply] at hx
    rw [hx,hrep,real_inner_self_eq_norm_sq]
  simp_rw [hdist]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable.sqrt

/-- Joint physical data with almost every slice in spatial L² define measurable
Bochner data; smoothness or a global L² norm in time are not required. -/
theorem exists_velocity_sections {ι : Type*} [MeasurableSpace ι] (τ : Measure ι) [SFinite τ]
    {F : ι × Space → Space} (hF : AEStronglyMeasurable F (τ.prod volume))
    (hs : ∀ᵐ t ∂τ, MemLp (fun x => F (t,x)) 2 volume) :
    ∃ H : ι → VelocityL2, StronglyMeasurable H ∧
      ∀ᵐ t ∂τ, (H t : Space → Space) =ᵐ[volume] fun x => F (t,x) := by
  classical
  let G := hF.mk F
  have hm : StronglyMeasurable G := hF.stronglyMeasurable_mk
  let N (t : ι) := eLpNorm (fun x => G (t,x)) 2 volume
  have hN : Measurable N := by
    have h (t : ι) : N t = (∫⁻ x, ‖G (t,x)‖ₑ^2)^((2:ℝ)⁻¹) := by
      change eLpNorm (fun x => G (t,x)) 2 volume = _
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      norm_num
    simp_rw [show N = (fun t => (∫⁻ x, ‖G (t,x)‖ₑ^2)^((2:ℝ)⁻¹)) from funext h]
    exact ((hm.measurable.enorm.pow_const (2:ℕ)).lintegral_prod_right' (ν := volume)).pow_const _
  let S := {t | N t < ∞}
  have hS : MeasurableSet S := measurableSet_lt hN measurable_const
  let V := (Prod.fst ⁻¹' S : Set (ι × Space)).indicator G
  have hV : StronglyMeasurable V := hm.indicator (measurable_fst hS)
  have good (t : ι) : MemLp (fun x => V (t,x)) 2 volume := by
    by_cases ht : t ∈ S
    · have eqg : (fun x => V (t,x)) = fun x => G (t,x) := by funext x; simp [V,ht]
      rw [eqg]
      exact ⟨(hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ht⟩
    · have eqz : (fun x => V (t,x)) = (0 : Space → Space) := by funext x; simp [V,ht]
      rw [eqz]
      exact MemLp.zero
  let H (t : ι) : VelocityL2 := (good t).toLp _
  have hrep (t : ι) : (H t : Space → Space) =ᵐ[volume] fun x => V (t,x) := (good t).coeFn_toLp
  refine ⟨H, stronglyMeasurable_velocity_sections H hV hrep, ?_⟩
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hF.ae_eq_mk,hs] with t he ht
  have hG : t ∈ S := ((memLp_congr_ae he).mp ht).2
  refine (hrep t).trans ?_
  filter_upwards [he] with x hx
  simpa [V,hG] using hx.symm

end ChaplyginBlowup.Helmholtz
