import ChaplyginBlowup.JacobiCorrectedMaterialClosedRates
import ChaplyginBlowup.JacobiOrdinaryExistence
import ChaplyginBlowup.JacobiVelocityMap

/-! The corrected material equation on the velocity of the original
variational displacement, before the time trace is taken. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational Helmholtz

set_option maxHeartbeats 5000000 in
theorem OrdinaryJacobiSolution.exists_correctedMaterialEquation_same_velocity_closedRates
    {T : ℝ} {X Y v : SpaceTime → Space} {ρ β βseed : SpaceTime → ℝ}
    {G : MassSlabL2 T ρ} (sol : OrdinaryJacobiSolution X v ρ βseed G)
    (hT : 0 < T)
    (hX : ContinuousOn X (slabInterior T))
    (hXs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => X (t,x)))
    (hYs : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => Y (t,x)))
    (hYm : Measurable Y)
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (hρ : ContDiffOn ℝ 2 ρ (slabInterior T))
    (hρpos : ∀ y ∈ (slabInterior T : Set SpaceTime), 0 < ρ y)
    (hγ : ContinuousOn (relativeMassResidual ρ v) (slabInterior T))
    (hWc : ContinuousOn (lagrangianMass X ρ) (slabInterior T))
    (hODE : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => X (s,a))
      (v (flowLift X (t,a))) (Icc 0 T) (t:ℝ))
    (hRate : ∀ (t : Icc (0:ℝ) T) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (relativeMassResidual ρ v (flowLift X (t,a))*lagrangianMass X ρ (t,a)) (Icc 0 T) (t:ℝ))
    (hXY : ∀ z ∈ (slabInterior T : Set SpaceTime), flowLift Y (flowLift X z) = z)
    (hYX : ∀ y ∈ (slabInterior T : Set SpaceTime), flowLift X (flowLift Y y) = y)
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t,a))
    (hInv : ∀ t ∈ Icc 0 T, ∀ a, IsUnit (velocityJacobian X (t,a)))
    {C₀ κ d : ℝ} (hC₀ : 0 < C₀)
    (hCbd : ∀ t ∈ Icc 0 T, ∀ a,
      ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C₀)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hκ : 0 < κ) (hρbd : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), κ ≤ ρ y ∧ ρ y ≤ d)
    (flow : FlowSpatialFamily T X v) (mass : MassSpatialFamily T X v ρ)
    (K B : SlabEndomorphism T)
    (hK : ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X))
    (hB : ActsAsSlabCoefficient B (fun z => β (flowLift X z) • 1))
    (hA : MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ))
    (hβ : MemLp (fun y => β y • (1 : Space →L[ℝ] Space)) ∞ (slabMassMeasure T ρ))
    (hγb : MemLp (fun y => relativeMassResidual ρ v y/2) ∞ (slabMassMeasure T ρ))
    (G₀ G₁ : MassSlabL2 T ρ)
    (hEquation : solvesJacobiLabel X v ρ β G₀ G₁ sol.displacement) :
    let μ := slabMassMeasure T ρ
    let A := operatorFieldOnL2 μ (hA.toLp (velocityJacobian v))
    let W := operatorFieldOnL2 μ (hβ.toLp _)
    let S : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
    let R := operatorFieldOnL2 μ ((S.comp_memLp' hγb).toLp _)
    ∃ Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ,
      IsSliceSolenoidalProjection ρ Q ∧ Q sol.velocity = sol.velocity ∧
      let z := sol.velocity-Q G₁
      let H := (A-R-R) z
      IsWeakMassMaterialDerivative ρ v z
        (Q (G₀-A.adjoint (G₁-Q G₁)-(A-W) (z+Q G₁))+(H-Q H)) := by
  intro μ A W S R
  obtain ⟨L,M,J,Q,u,hL,hM,hJ,hu,hQ,hs,hEq⟩ :=
    exists_correctedMaterialEquation_of_displacement_closedRates hT hX hXs hYs hYm hv hρ hρpos
      hγ hWc hODE hRate hXY hYX hw hInv hC₀ hCbd hpres hκ hρbd flow mass K B hK hB
      hA hβ hγb G₀ G₁ sol.displacement hEquation
  have hSlab : MeasurableSet (slabInterior T : Set SpaceTime) :=
    (slabInterior T).isOpen.measurableSet
  have hMass : AEMeasurable (lagrangianMass X ρ) (slabVolume T) := hWc.aemeasurable hSlab
  have hPos : ∀ᵐ y ∂slabVolume T, 0 < lagrangianMass X ρ y :=
    (ae_restrict_mem hSlab).mono fun y hy => hw y.1 (Ioo_subset_Icc_self hy.1) y.2
  have hScaling := slabCoefficient_unique hM sol.massScaling_rep
  obtain ⟨kin⟩ := nonempty_physicalJacobiKinematics hpres hMass hPos L hL hJ hA hu
  rw [hScaling] at kin
  have huSame : u = sol.velocity := kin.velocity_unique sol.kinematics L hL
  subst u
  exact ⟨Q,hQ,hs,hEq⟩

end ChaplyginBlowup.Acoustic
