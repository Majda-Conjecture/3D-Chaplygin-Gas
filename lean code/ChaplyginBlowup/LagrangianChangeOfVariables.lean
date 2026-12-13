import ChaplyginBlowup.LagrangianMassTransport
import ChaplyginBlowup.TimeSobolevSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Change variables along the flow to equate integrals with respect to the Eulerian and Lagrangian mass measures. -/

noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Matrix

namespace ChaplyginBlowup.Acoustic

/-- Keeping time fixed in the lift adds a unit diagonal block to the spatial Jacobian. -/
theorem flowLift_det {X : SpaceTime → Space} {z : SpaceTime}
    (hX : DifferentiableAt ℝ X z) :
    ((fst ℝ ℝ Space).prod (fderiv ℝ X z)).det =
      (Piola.jacobian (fun b => X (z.1, b)) z.2).det := by
  let b₀ := Module.Basis.singleton Unit ℝ
  let b₁ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let D := fderiv ℝ X z
  let L := (fst ℝ ℝ Space).prod D
  let B := (D.comp (inr ℝ ℝ Space)).toLinearMap
  let C : Matrix (Fin 3) Unit ℝ := Matrix.of (fun i j => b₁.repr (D (b₀ j, 0)) i)
  have hslice : HasFDerivAt (fun b => X (z.1, b)) (D.comp (inr ℝ ℝ Space)) z.2 :=
    hX.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  have hmatrix : LinearMap.toMatrix (b₀.prod b₁) (b₀.prod b₁) L.toLinearMap =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 C (LinearMap.toMatrix b₁ b₁ B) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · have hij : i = j := Subsingleton.elim i j
      simp [LinearMap.toMatrix_apply, L, Matrix.fromBlocks_apply₁₁, hij]
    · simp [LinearMap.toMatrix_apply, L, Matrix.fromBlocks_apply₁₂]
    · simp [LinearMap.toMatrix_apply, L, Matrix.fromBlocks_apply₂₁, C]
    · simp [LinearMap.toMatrix_apply, L, Matrix.fromBlocks_apply₂₂, B]
  have hjac : Piola.jacobian (fun b => X (z.1, b)) z.2 =
      LinearMap.toMatrix b₁ b₁ B := by
    rw [Piola.jacobian_eq_matrix hslice.differentiableAt, hslice.fderiv]
  change L.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix (b₀.prod b₁), hmatrix, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, hjac]

/-- Lebesgue time–space measure on the open time slab. -/
def slabVolume (T : ℝ) : Measure SpaceTime :=
  volume.restrict (Ioo 0 T ×ˢ (univ : Set Space))

/-- The actual (L^2) mass measure, with density measured against time–space Lebesgue measure. -/
def slabMassMeasure (T : ℝ) (ρ : SpaceTime → ℝ) : Measure SpaceTime :=
  (slabVolume T).withDensity (ENNReal.ofReal ∘ ρ)

theorem slabVolume_eq_prod (T : ℝ) :
    slabVolume T = (TimeSobolev.timeMeasure T).prod (volume : Measure Space) := by
  rw [TimeSobolev.timeMeasure, ← restrict_Ioo_eq_restrict_Ioc]
  exact (Measure.restrict_prod_eq_prod_univ _).symm

private theorem map_withDensity_comp {μ : Measure SpaceTime} {F : SpaceTime → SpaceTime}
    (hF : Measurable F) {r : SpaceTime → ℝ≥0∞} (hr : Measurable r) :
    (μ.withDensity (r ∘ F)).map F = (μ.map F).withDensity r := by
  ext s hs
  rw [Measure.map_apply hF hs, withDensity_apply _ (hF hs), withDensity_apply _ hs,
    setLIntegral_map hs hr hF]
  rfl

/-- Change of variables for the flow sends the Lagrangian mass measure to the Eulerian one. -/
theorem measurePreserving_flowLift_mass_of_differentiableAt {T : ℝ}
    {X : SpaceTime → Space} (hXm : Measurable X)
    (hXd : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), DifferentiableAt ℝ X z)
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
    fun z hz => (flowLift_hasFDerivAt (hXd z hz)).hasFDerivWithinAt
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
    simp only [comp_apply, Pi.mul_apply, r, j, D, lagrangianMass, flowLift_det (hXd z hz),
      abs_of_nonneg (hJ z hz), ENNReal.ofReal_mul hρz, mul_comm]
  change ((slabVolume T).withDensity (ENNReal.ofReal ∘ lagrangianMass X ρ)).map (flowLift X)
    = (slabVolume T).withDensity r
  rw [withDensity_congr_ae he, withDensity_mul₀ hj (hr.comp hFm).aemeasurable,
    map_withDensity_comp hFm hr, hmapJ]

theorem measurePreserving_flowLift_mass {T : ℝ} {O : Set SpaceTime} (hO : IsOpen O)
    {X : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hXm : Measurable X)
    (hS : Ioo 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hbij : ∀ t ∈ Ioo 0 T, Bijective (fun a => X (t, a)))
    (hJ : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space),
      0 ≤ (Piola.jacobian (fun b => X (z.1, b)) z.2).det)
    {ρ : SpaceTime → ℝ} (hρm : Measurable ρ)
    (hρ : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), 0 ≤ ρ z) :
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ) :=
  measurePreserving_flowLift_mass_of_differentiableAt hXm
    (fun z hz => (hX.contDiffAt (hO.mem_nhds (hS hz))).differentiableAt (by simp)) hbij hJ hρm hρ

abbrev MassSlabL2 (T : ℝ) (ρ : SpaceTime → ℝ) := Lp Space 2 (slabMassMeasure T ρ)

/-- Composition with the flow on the actual weighted (L^2) space. -/
def lagrangianMassL2Pullback {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (h : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ)) :
    MassSlabL2 T ρ →ₗᵢ[ℝ] MassSlabL2 T (lagrangianMass X ρ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (flowLift X) h

theorem lagrangianMassL2Pullback_ae {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (h : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ)) (f : MassSlabL2 T ρ) :
    lagrangianMassL2Pullback h f =ᵐ[slabMassMeasure T (lagrangianMass X ρ)] f ∘ flowLift X :=
  Lp.coeFn_compMeasurePreserving f h

end ChaplyginBlowup.Acoustic
