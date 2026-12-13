import ChaplyginBlowup.LagrangianVelocityTrace
import ChaplyginBlowup.LagrangianPiolaWeakForm
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! Reconstruction of a physical (L²) field from its normalised label field. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

/-- The inverse square-root multiplier sends a genuine unweighted (L²) field
to the density-weighted (L²) space. -/
theorem memLp_inv_sqrt_density {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {w : α → ℝ}
    (hwm : AEMeasurable w μ) (hwp : ∀ᵐ x ∂μ, 0 < w x) {g : α → E} (hg : MemLp g 2 μ) :
    MemLp (fun x => (Real.sqrt (w x))⁻¹ • g x) 2 (μ.withDensity (ENNReal.ofReal ∘ w)) := by
  let f (x : α) := (Real.sqrt (w x))⁻¹ • g x
  let δ (x : α) := (w x).toNNReal
  have hδ : AEMeasurable δ μ := measurable_real_toNNReal.comp_aemeasurable hwm
  have hScalar : AEStronglyMeasurable (fun x => (Real.sqrt (w x))⁻¹) μ :=
    (measurable_inv.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable hwm)).aestronglyMeasurable
  have ha : AEStronglyMeasurable f (μ.withDensity (ENNReal.ofReal ∘ w)) :=
    (hScalar.smul hg.1).mono_ac (withDensity_absolutelyContinuous _ _)
  have hI : Integrable (fun x => ‖g x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hg.1).mp hg
  have hEq : (fun x => ‖g x‖ ^ 2) =ᵐ[μ] fun x => δ x • ‖f x‖ ^ 2 := by
    filter_upwards [hwp] with x hx
    have hi : 0 ≤ (Real.sqrt (w x))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    change ‖g x‖ ^ 2 = δ x • ‖(Real.sqrt (w x))⁻¹ • g x‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi, mul_pow, inv_pow, Real.sq_sqrt hx.le]
    change ‖g x‖ ^ 2 = (↑((w x).toNNReal) : ℝ) * ((w x)⁻¹ * ‖g x‖ ^ 2)
    rw [Real.coe_toNNReal _ hx.le, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
  have hW := (integrable_withDensity_iff_integrable_smul₀ hδ).mpr (hI.congr hEq)
  exact (memLp_two_iff_integrable_sq_norm ha).mpr hW

namespace Acoustic

/-- The measurable inverse of the label map is mass preserving on the slab. -/
theorem measurePreserving_inverseFlowLift_mass {T : ℝ} {X Y : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hY : Measurable Y)
    (hInv : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z) :
    MeasurePreserving (flowLift Y) (slabMassMeasure T ρ) (slabMassMeasure T (lagrangianMass X ρ)) := by
  have hY' : Measurable (flowLift Y) := measurable_fst.prodMk hY
  have hSlab : ∀ᵐ z ∂slabVolume T, z ∈ Ioo 0 T ×ˢ (univ : Set Space) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hWeighted : ∀ᵐ z ∂slabMassMeasure T (lagrangianMass X ρ),
      z ∈ Ioo 0 T ×ˢ (univ : Set Space) :=
    (withDensity_absolutelyContinuous (slabVolume T) (ENNReal.ofReal ∘ lagrangianMass X ρ)).ae_le hSlab
  have hAe : (flowLift Y ∘ flowLift X) =ᵐ[slabMassMeasure T (lagrangianMass X ρ)] id :=
    hWeighted.mono hInv
  refine ⟨hY', ?_⟩
  rw [← hX.map_eq, Measure.map_map hY' hX.measurable, Measure.map_congr hAe, Measure.map_id]

/-- Every jointly square-integrable normalised label field is the actual
mass-normalised pullback of a physical (L²) field. -/
theorem exists_physical_of_normalisedLabel {T : ℝ} {X Y : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hY : Measurable Y)
    (hInv : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z)
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    {g : SpaceTime → Space} (hg : MemLp g 2 (slabVolume T)) :
    ∃ r : SpaceTime → Space, MemLp r 2 (slabMassMeasure T ρ) ∧
      (∀ᵐ z ∂slabVolume T, Real.sqrt (lagrangianMass X ρ z) • r (flowLift X z) = g z) ∧
      (∫ y, ‖r y‖ ^ 2 ∂slabMassMeasure T ρ) = ∫ z, ‖g z‖ ^ 2 ∂slabVolume T := by
  let R (z : SpaceTime) := (Real.sqrt (lagrangianMass X ρ z))⁻¹ • g z
  let r := R ∘ flowLift Y
  have hp : MemLp R 2 (slabMassMeasure T (lagrangianMass X ρ)) := memLp_inv_sqrt_density hwm hwp hg
  have hr : MemLp r 2 (slabMassMeasure T ρ) := hp.comp_measurePreserving
    (measurePreserving_inverseFlowLift_mass hX hY hInv)
  have hSlab : ∀ᵐ z ∂slabVolume T, z ∈ Ioo 0 T ×ˢ (univ : Set Space) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hAct : (fun z => Real.sqrt (lagrangianMass X ρ z) • r (flowLift X z)) =ᵐ[slabVolume T] g := by
    filter_upwards [hSlab, hwp] with z hz hw
    change Real.sqrt (lagrangianMass X ρ z) • R (flowLift Y (flowLift X z)) = g z
    rw [hInv z hz]
    dsimp only [R]
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hw).ne', one_smul]
  refine ⟨r, hr, hAct, (sqrtMassVelocity_energy hX hwm hwp hr).2.symm.trans ?_⟩
  exact integral_congr_ae (hAct.mono fun _ h => congrArg (fun x : Space => ‖x‖ ^ 2) h)

/-- Both actual fields are scaled by the square root of the mass in the
label inner product. -/
theorem normalisedFields_inner_eq {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 ≤ lagrangianMass X ρ z)
    {r φ : SpaceTime → Space} (hr : MemLp r 2 (slabMassMeasure T ρ))
    (hφ : MemLp φ 2 (slabMassMeasure T ρ)) :
    let pull (f : SpaceTime → Space) (z : SpaceTime) :=
      Real.sqrt (lagrangianMass X ρ z) • f (flowLift X z)
    (∫ y, ⟪r y, φ y⟫ ∂slabMassMeasure T ρ) = ∫ z, ⟪pull r z, pull φ z⟫ ∂slabVolume T := by
  intro pull
  have hI := integrable_inner_of_memLp hr hφ
  rw [integral_mass_pullback hX hwm hwp hI.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hwp] with z hz
  simp only [pull, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two, Real.sq_sqrt hz]

end Acoustic
end ChaplyginBlowup
