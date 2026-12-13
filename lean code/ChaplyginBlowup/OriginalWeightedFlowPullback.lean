import ChaplyginBlowup.NormalisedSlabEquivalence
import ChaplyginBlowup.LagrangianFlowBounds

/-! The physical measure and label isometry for the actual initialized
flow used in the weighted Neumann inverse. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 5000000 in
/-- At zero order the mass pullback needs only the first joint derivative
inside the slab and the positive spatial determinant of the actual flow. -/
theorem exists_normalisedSlabFlowData_of_closedJacobian {T : ℝ}
    {X Y : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 1 X (Icc 0 T ×ˢ (univ : Set Space)))
    (hXm : Measurable X) (hYm : Measurable Y) (hρm : Measurable ρ)
    (hρpos : ∀ y ∈ Icc 0 T ×ˢ (univ : Set Space), 0 < ρ y)
    (hDet : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space),
      0 < (Piola.jacobian (fun a => X (z.1,a)) z.2).det)
    (hMass : ContinuousOn (lagrangianMass X ρ) (Icc 0 T ×ˢ (univ : Set Space)))
    (hInv : ∀ t ∈ Icc 0 T, ∀ x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) :
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ) ∧
    AEMeasurable (lagrangianMass X ρ) (slabVolume T) ∧
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) ∧
    ∃ L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2,
      ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        L f t x = pullNormalised X ρ f (t,x) := by
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hSO : S ⊆ Icc 0 T ×ˢ (univ : Set Space) := fun z hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hOpen : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hXY (z : SpaceTime) (hz : z ∈ S) : flowLift Y (flowLift X z) = z :=
    Prod.ext rfl (hInv z.1 (Ioo_subset_Icc_self hz.1) z.2).2
  have hBij (t : ℝ) (ht : t ∈ Ioo 0 T) : Function.Bijective (fun a => X (t,a)) := by
    have left : Function.LeftInverse (fun x => Y (t,x)) (fun x => X (t,x)) :=
      fun x => (hInv t (Ioo_subset_Icc_self ht) x).2
    have right : Function.RightInverse (fun x => Y (t,x)) (fun x => X (t,x)) :=
      fun x => (hInv t (Ioo_subset_Icc_self ht) x).1
    exact ⟨Function.LeftInverse.injective left,Function.RightInverse.surjective right⟩
  have hPres := measurePreserving_flowLift_mass_of_differentiableAt hXm
    (fun z hz => ((hX.mono hSO).contDiffAt (hOpen.mem_nhds hz)).differentiableAt one_ne_zero)
    hBij (fun z hz => (hDet z (hSO hz)).le) hρm (fun z hz => (hρpos z (hSO hz)).le)
  have hWm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) := (hMass.mono hSO).aemeasurable hSm
  have hWpos : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z := by
    filter_upwards [ae_restrict_mem hSm] with z hz
    exact mul_pos (hρpos _ ⟨Ioo_subset_Icc_self hz.1,mem_univ _⟩) (hDet z (hSO hz))
  exact ⟨hPres,hWm,hWpos,exists_normalisedSlabL2Equiv hPres hYm hXY hWm hWpos⟩

set_option maxHeartbeats 5000000 in
/-- The original flow preserves the physical mass, and its label graph
uses the isometry for the very same initialized flow. -/
theorem exists_normalisedSlabFlowData_of_contDiffTwo {T : ℝ}
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X Y v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hXm : Measurable X) (hYm : Measurable Y)
    (hv : ContDiffOn ℝ 2 v U) (hρ : ContinuousOn ρ U) (hρm : Measurable ρ)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInit : ∀ a, X (0,a) = a)
    (hOslab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUslab : Icc 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hInv : ∀ t ∈ Icc 0 T, ∀ x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) :
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ) ∧
    AEMeasurable (lagrangianMass X ρ) (slabVolume T) ∧
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) ∧
    ∃ L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2,
      ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        L f t x = pullNormalised X ρ f (t,x) := by
  have hDet (z : SpaceTime) (hz : z ∈ Icc 0 T ×ˢ (univ : Set Space)) :
      0 < (Piola.jacobian (fun a => X (z.1,a)) z.2).det :=
    flowDeterminant_pos_of_contDiffTwo hO hU hX hv hmap hflow hInit
      (fun t ht => hOslab ⟨ht,mem_univ z.2⟩) hz.1
  exact exists_normalisedSlabFlowData_of_closedJacobian
    ((hX.of_le (by norm_num)).mono hOslab) hXm hYm hρm (fun z hz => hρpos z (hUslab hz)) hDet
    ((lagrangianMass_continuousOn_of_contDiffTwo hO hX hρ hmap).mono hOslab) hInv

end ChaplyginBlowup.Acoustic
