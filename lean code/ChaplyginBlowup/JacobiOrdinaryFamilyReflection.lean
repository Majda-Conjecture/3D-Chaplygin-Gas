import ChaplyginBlowup.JacobiLabelSolutionOriginReflection
import ChaplyginBlowup.JacobiOrdinaryVelocityOriginReflection
import ChaplyginBlowup.JacobiPhysicalCurvatureReflection
import ChaplyginBlowup.ClosedParticleFlowReflection
import ChaplyginBlowup.SoundMassSlabMeasureReflection

/-! Reflection of the actual ordinary Jacobi family follows from
the original coercive displacement problem and its kinematics. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 14000000 in
theorem ordinaryJacobiFamily_commutes_originReflection {T : ℝ} {X v : SpaceTime → Space}
    {ρ b : SpaceTime → ℝ}
    (hρm : Measurable ρ)
    (hv : ContDiffOn ℝ 2 v (slabInterior T)) (hρ : ContDiffOn ℝ 2 ρ (slabInterior T))
    (hρ₀ : ∀ z ∈ slabInterior T, 0 < ρ z)
    (hvOdd : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x))
    (hEven : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ρ (t,-x) = ρ (t,x))
    (hbEven : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, b (t,-x) = b (t,x))
    (hXOdd : ∀ t ∈ Ioo (0:ℝ) T, ∀ a, X (t,-a) = -X (t,a))
    (hXDiff : ∀ t ∈ Ioo (0:ℝ) T, Differentiable ℝ (fun a => X (t,a)))
    (hXq : Measure.QuasiMeasurePreserving (flowLift X) (slabVolume T) (slabVolume T))
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    (J : (G : MassSlabL2 T ρ) → OrdinaryJacobiSolution X v ρ b G)
    (hUnique : ∀ (G : MassSlabL2 T ρ) z, solvesJacobiLabel X v ρ b (G : SpaceTime → Space) 0 z →
      z = (J G).displacement) :
    ∀ G : MassSlabL2 T ρ,
      let R := soundMassSlabReflection (soundMassSlabReflection_measurePreserving (T := T) hρm hEven)
      (J (R G)).velocity = R (J G).velocity := by
  let I := slabInterior T
  have hR : MapsTo soundSpaceReflect I I := fun z hz => ⟨hz.1,mem_univ _⟩
  have hρpos : ∀ᵐ z ∂slabVolume T, 0 < ρ z := by
    change ∀ᵐ z ∂volume.restrict (I : Set SpaceTime), 0 < ρ z
    exact (ae_restrict_mem I.isOpen.measurableSet).mono hρ₀
  have hVol : slabVolume T ≪ slabMassMeasure T ρ :=
    withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp hρm).aemeasurable
      (hρpos.mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')
  have hA (z : SpaceTime) (hz : z ∈ I) :
      velocityJacobian v (z.1,-z.2) = velocityJacobian v z := by
    exact velocityJacobian_reflection_of_odd_slice (hvOdd z.1 hz.1)
      (((hv.contDiffAt (I.isOpen.mem_nhds hz)).differentiableAt (by norm_num)).comp z.2
        (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt)
  have hAv : ∀ᵐ z ∂slabMassMeasure T ρ, velocityJacobian v (z.1,-z.2) = velocityJacobian v z :=
    (withDensity_absolutelyContinuous (slabVolume T) _).ae_le
      ((ae_restrict_mem (μ := (volume : Measure SpaceTime)) I.isOpen.measurableSet).mono hA)
  have hOdd := (ae_timeInterior T).mono hXOdd
  have hX : ∀ᵐ t ∂timeMeasure T, ∀ a, inverseFlowJacobian X (t,-a) = inverseFlowJacobian X (t,a) :=
    (ae_timeInterior T).mono fun t ht a => congrArg Ring.inverse
      (velocityJacobian_reflection_of_odd_slice (hXOdd t ht) (hXDiff t ht a))
  have hMass : ∀ᵐ t ∂timeMeasure T, ∀ a, lagrangianMass X ρ (t,-a) = lagrangianMass X ρ (t,a) :=
    (ae_timeInterior T).mono fun t ht a =>
      lagrangianMass_reflection_of_odd_slice (hXOdd t ht) (hEven t ht) (hXDiff t ht a)
  have hK : ∀ᵐ t ∂timeMeasure T, ∀ a,
      jacobiCurvature ρ v (flowLift X (t,-a)) = jacobiCurvature ρ v (flowLift X (t,a)) := by
    filter_upwards [ae_timeInterior T] with t ht a
    change jacobiCurvature ρ v (t,X (t,-a)) = jacobiCurvature ρ v (t,X (t,a))
    rw [hXOdd t ht a]
    have hz : (t,X (t,a)) ∈ I := ⟨ht,mem_univ _⟩
    exact jacobiCurvature_reflection_of_contDiffTwo (O := (I : Set SpaceTime)) (v := v) (ρ := ρ)
      (z := (t,X (t,a))) I.isOpen hR hv hρ (fun z hz => (hρ₀ z hz).ne')
      (fun z hz => hvOdd z.1 hz.1 z.2) (fun z hz => hEven z.1 hz.1 z.2) hz
  have hAl : ∀ᵐ t ∂timeMeasure T, ∀ a,
      velocityJacobian v (flowLift X (t,-a)) = velocityJacobian v (flowLift X (t,a)) := by
    filter_upwards [ae_timeInterior T] with t ht a
    change velocityJacobian v (t,X (t,-a)) = velocityJacobian v (t,X (t,a))
    rw [hXOdd t ht a]
    exact hA (t,X (t,a)) ⟨ht,mem_univ _⟩
  intro G R
  let hμ := soundMassSlabReflection_measurePreserving (T := T) hρm hEven
  have hSrc := jacobiSource_originReflection_pullback (T := T) (X := X) (ρ := ρ) hμ hXq hVol hOdd G
  have hB : ∀ᵐ t ∂timeMeasure T, ∀ a,
      b (flowLift X (t,-a)) = b (flowLift X (t,a)) := by
    filter_upwards [ae_timeInterior T] with t ht a
    change b (t,X (t,-a)) = b (t,X (t,a))
    rw [hXOdd t ht a,hbEven t ht]
  have hz : solvesJacobiLabel X v ρ b (R G : SpaceTime → Space) 0 (jacobiGraphReflection T (J G).displacement) :=
    SolvesJacobiLabel.originReflection (T := T) (X := X) (v := v) (ρ := ρ) (b := b)
      (G₀ := (G : SpaceTime → Space)) (G₁ := 0) (G₀' := (R G : SpaceTime → Space)) (G₁' := 0)
      (z := (J G).displacement) (J G).displacement_equation hX hMass hK hB hAl hSrc
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp)
  have hDisp := (hUnique (R G) _ hz).symm
  exact OrdinaryJacobiSolution.velocity_eq_originReflection (T := T) (X := X) (v := v) (ρ := ρ) (b := b)
    (G := G) (H := R G) hμ hXq hVol hOdd hMass hAv L hL (J G) (J (R G)) hDisp

end ChaplyginBlowup.Acoustic
