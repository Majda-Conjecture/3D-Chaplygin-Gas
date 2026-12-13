import ChaplyginBlowup.ClosedSlabJointFlow
import ChaplyginBlowup.SpatialFlowMassProjection

/-! The original mass change of variables uses the genuine first
derivative, and each closed-slab time slice gives its mass isometry. -/

noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Matrix

namespace ChaplyginBlowup.Acoustic

open Helmholtz

private theorem map_withDensity_comp {μ : Measure SpaceTime} {F : SpaceTime → SpaceTime}
    (hF : Measurable F) {r : SpaceTime → ℝ≥0∞} (hr : Measurable r) :
    (μ.withDensity (r ∘ F)).map F = (μ.map F).withDensity r := by
  ext s hs
  rw [Measure.map_apply hF hs, withDensity_apply _ (hF hs), withDensity_apply _ hs,
    setLIntegral_map hs hr hF]
  rfl

/-- Change of variables for the flow sends the Lagrangian mass measure to the Eulerian one. -/
theorem measurePreserving_flowLift_mass_of_differentiable {T : ℝ}
    {X : SpaceTime → Space}
    (hX : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), DifferentiableAt ℝ X z) (hXm : Measurable X)
    (hbij : ∀ t ∈ Ioo 0 T, Bijective (fun a => X (t, a)))
    (hJ : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space),
      0 ≤ (Piola.jacobian (fun b => X (z.1, b)) z.2).det)
    {ρ : SpaceTime → ℝ} (hρm : Measurable ρ)
    (hρ : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), 0 ≤ ρ z) :
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ) := by
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hFm : Measurable (flowLift X) := measurable_fst.prodMk hXm
  refine ⟨hFm, ?_⟩
  have hXin : InjOn (flowLift X) S := by
    rintro ⟨s, a⟩ ha ⟨t, b⟩ hb he
    have hst : s = t := congrArg Prod.fst he
    subst t
    exact congrArg (s, ·) ((hbij s ha.1).1 (congrArg Prod.snd he))
  have himage : flowLift X '' S = S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.1, mem_univ _⟩
    · intro hz
      obtain ⟨a, ha⟩ := (hbij z.1 hz.1).2 z.2
      exact ⟨(z.1, a), ⟨hz.1, mem_univ _⟩, Prod.ext rfl ha⟩
  let D (z : SpaceTime) := (fst ℝ ℝ Space).prod (fderiv ℝ X z)
  have hD : ∀ z ∈ S, HasFDerivWithinAt (flowLift X) (D z) S z :=
    fun z hz => (flowLift_hasFDerivAt (hX z hz)).hasFDerivWithinAt
  let j (z : SpaceTime) := ENNReal.ofReal |(D z).det|
  let r : SpaceTime → ℝ≥0∞ := ENNReal.ofReal ∘ ρ
  have hr : Measurable r := ENNReal.measurable_ofReal.comp hρm
  have hj : AEMeasurable j (slabVolume T) :=
    aemeasurable_ofReal_abs_det_fderivWithin volume hSm hD
  have hmapJ : ((slabVolume T).withDensity j).map (flowLift X) = slabVolume T := by
    have hm := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure SpaceTime))
      hSm.nullMeasurableSet hD hXin
    rw [himage] at hm
    exact hm
  have he : (ENNReal.ofReal ∘ lagrangianMass X ρ) =ᵐ[slabVolume T] j * (r ∘ flowLift X) := by
    filter_upwards [ae_restrict_mem hSm] with z hz
    have hρz : 0 ≤ ρ (flowLift X z) := hρ _ ⟨hz.1, mem_univ _⟩
    simp only [comp_apply, Pi.mul_apply, r, j, D, lagrangianMass, flowLift_det (hX z hz),
      abs_of_nonneg (hJ z hz), ENNReal.ofReal_mul hρz, mul_comm]
  change ((slabVolume T).withDensity (ENNReal.ofReal ∘ lagrangianMass X ρ)).map (flowLift X)
    = (slabVolume T).withDensity r
  rw [withDensity_congr_ae he, withDensity_mul₀ hj (hr.comp hFm).aemeasurable,
    map_withDensity_comp hFm hr, hmapJ]

theorem ClosedSlabFlowRegularity.massChangeOfVariables {T : ℝ} (hT : 0 < T)
    (e : ℝ → Space ≃ₜ Space) {v : SpaceTime → Space} {ρ : SpaceTime → ℝ} :
    let X (z : SpaceTime) := e z.1 z.2
    let S := Icc 0 T ×ˢ (univ : Set Space)
    ClosedSlabFlowRegularity T X v → ContinuousOn v S → Measurable X → Measurable ρ →
    (∀ z ∈ S, 0 < ρ z) → (∀ z ∈ S, 0 < lagrangianMass X ρ z) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (e t : Space → Space)) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ) ∧
      ∀ t : Icc (0:ℝ) T, MeasurePreserving (e t)
        (massMeasure (fun x => lagrangianMass X ρ (t,x))) (massMeasure (fun x => ρ (t,x))) := by
  intro X S h hvc hXm hρm hρpos hw hXs
  let I := Icc (0:ℝ) T
  let O := Ioo 0 T ×ˢ (univ : Set Space)
  have hIs : O ⊆ S := fun z hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hXc := h.contDiffOn_one hT hvc (fun t => (hXs t).differentiable (by simp))
  have hXd (z : SpaceTime) (hz : z ∈ O) : DifferentiableAt ℝ X z :=
    ((hXc.mono hIs).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)).differentiableAt one_ne_zero
  have hDet (t : ℝ) (ht : t ∈ I) (x : Space) : 0 < (Piola.jacobian (fun y : Space => X (t,y)) x).det :=
    pos_of_mul_pos_right (hw (t,x) ⟨ht,mem_univ _⟩) (hρpos (t,X (t,x)) ⟨ht,mem_univ _⟩).le
  refine ⟨measurePreserving_flowLift_mass_of_differentiable hXd hXm (fun t _ => (e t).bijective)
    (fun z hz => (hDet z.1 (Ioo_subset_Icc_self hz.1) z.2).le) hρm (fun y hy => (hρpos y (hIs hy)).le),?_⟩
  intro t
  have hJ (x : Space) : (fderiv ℝ (e t : Space → Space) x).det =
      (Piola.jacobian (fun a : Space => X (t,a)) x).det :=
    spatial_fderiv_det_eq_piola ((hXs t).differentiable (by simp) x)
  have hWeight : (fun x : Space => lagrangianMass X ρ (t,x)) = fun x =>
      ρ (t,e t x)*(fderiv ℝ (e t : Space → Space) x).det := by
    funext x
    rw [hJ]
    rfl
  rw [hWeight]
  exact measurePreserving_spatial_mass (X := e t) (ρ := fun x => ρ ((t:ℝ),x)) (hXs t)
    (hρm.comp (measurable_const.prodMk measurable_id))
    (fun x => (hρpos ((t:ℝ),x) ⟨t.property,mem_univ x⟩).le)
    (fun x => by rw [hJ x]; exact (hDet t t.property x).le)

end ChaplyginBlowup.Acoustic
