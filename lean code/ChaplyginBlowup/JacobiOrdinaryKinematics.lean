import ChaplyginBlowup.NormalisedSlabCoefficient
import ChaplyginBlowup.JacobiOrdinarySolution

/-! Transport the two actual displacement terms separately to physical
space. The decomposition is needed for the two radial source estimates. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Physical displacement and material rate with the exact labelled
representatives and weighted Hilbert norms. -/
structure PhysicalJacobiKinematics {T : ℝ} (X v : SpaceTime → Space) (ρ : SpaceTime → ℝ)
    (η dη : TimeL2 T SpatialL2) (u : MassSlabL2 T ρ) where
  ξ : MassSlabL2 T ρ
  Dξ : MassSlabL2 T ρ
  ξ_norm : ‖ξ‖ = ‖η‖
  Dξ_norm : ‖Dξ‖ = ‖dη‖
  ξ_pullback : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
    η t a = pullNormalised X ρ ξ (t,a)
  Dξ_pullback : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
    dη t a = pullNormalised X ρ Dξ (t,a)
  velocity_ae : ∀ᵐ z ∂slabMassMeasure T ρ, u z = Dξ z-velocityJacobian v z (ξ z)

set_option maxHeartbeats 3900000 in
theorem nonempty_physicalJacobiKinematics {T : ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hPres : MeasurePreserving (flowLift X)
      (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    {J : SlabEndomorphism T} (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hA : MemLp (velocityJacobian v) ⊤ (slabMassMeasure T ρ))
    {η dη : TimeL2 T SpatialL2} {u : MassSlabL2 T ρ} (hu : L u = dη-J η) :
    Nonempty (PhysicalJacobiKinematics X v ρ η dη u) := by
  let μ := slabMassMeasure T ρ
  let ξ := L.symm η
  let Dξ := L.symm dη
  let A := operatorFieldOnL2 μ (hA.toLp (velocityJacobian v))
  have hA' : L (A ξ) = J η := by
    dsimp only [A,μ]
    rw [normalisedSlab_coefficient_apply hPres hwm hwp L hL hA hJ,show L ξ = η from L.apply_symm_apply η]
  have hw : u = Dξ-A ξ := by
    apply L.injective
    rw [map_sub,show L Dξ = dη from L.apply_symm_apply dη,hA',hu]
  have hξ := hL ξ
  have hDξ := hL Dξ
  rw [show L ξ = η from L.apply_symm_apply η] at hξ
  rw [show L Dξ = dη from L.apply_symm_apply dη] at hDξ
  refine ⟨⟨ξ,Dξ,L.symm.norm_map η,L.symm.norm_map dη,hξ,hDξ,?_⟩⟩
  filter_upwards [Lp.coeFn_sub Dξ (A ξ),operatorFieldOnL2_ae μ
    (hA.toLp (velocityJacobian v)) ξ,hA.coeFn_toLp] with z h₁ h₂ h₃
  rw [hw,h₁,Pi.sub_apply,show A ξ z = _ from h₂,h₃]

end ChaplyginBlowup.Acoustic
