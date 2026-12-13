import ChaplyginBlowup.JacobiOrdinaryExistenceKinematics
import ChaplyginBlowup.JacobiLabelDifference
import ChaplyginBlowup.JacobiPhysicalDifference

/-! The actual Eulerian velocity difference is represented by the
displacement and material rate of the differenced force. -/

noncomputable section

open Filter MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Helmholtz

set_option maxHeartbeats 4300000 in
theorem OrdinaryJacobiSolution.physicalDifference {T : ℝ}
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ} {G H : MassSlabL2 T ρ}
    (Z : OrdinaryJacobiSolution X v ρ b G) (W : OrdinaryJacobiSolution X v ρ b H)
    (D : OrdinaryJacobiSolution X v ρ b (G-H))
    (hUnique : ∀ z : Graph T SpatialL2,
      solvesJacobiLabel X v ρ b ((G-H : MassSlabL2 T ρ) : SpaceTime → Space) 0 z →
        z = D.displacement)
    (Q K B C : SlabEndomorphism T)
    (hQ : ∀ z : TimeL2 T SpatialL2, Q z = 0 ↔
      ∀ᵐ t ∂timeMeasure T, ∀ φ : ScalarTest,
        (∫ a, ⟪inverseFlowJacobian X (t,a) (z t a),gradient φ a⟫) = 0)
    (hOp : ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      let y := flowLift X (t,a)
      K u t a = jacobiCurvature ρ v y (u t a) ∧
      B u t a = b y • u t a ∧ C u t a = b y • velocityJacobian v y (u t a))
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a)) :
    Nonempty (PhysicalJacobiKinematics X v ρ
      (D.massScaling D.displacement.fst) (D.massScaling D.displacement.snd) (Z.velocity-W.velocity)) := by
  have hM : ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      D.massScaling u t a = massScaleLabelPath X ρ u t a := by
    intro u
    simpa only [massNormalisationCoefficient,massScaleLabelPath,smul_apply,one_apply_eq_self] using
      D.massScaling_rep u
  have h := hUnique _ (solvesJacobiLabel_sub Q D.massScaling K B C hQ hM hOp L hL
    Z.displacement_equation W.displacement_equation)
  have hMZ := slabCoefficient_unique Z.massScaling_rep D.massScaling_rep
  have hMW := slabCoefficient_unique W.massScaling_rep D.massScaling_rep
  have hVal : Z.massScaling Z.displacement.fst - W.massScaling W.displacement.fst =
      D.massScaling D.displacement.fst := by
    rw [hMZ,hMW,← map_sub]
    exact congrArg (fun z : Graph T SpatialL2 => D.massScaling z.fst) h
  have hDer : Z.massScaling Z.displacement.snd - W.massScaling W.displacement.snd =
      D.massScaling D.displacement.snd := by
    rw [hMZ,hMW,← map_sub]
    exact congrArg (fun z : Graph T SpatialL2 => D.massScaling z.snd) h
  exact ⟨by simpa only [hVal,hDer] using Z.kinematics.sub L hL W.kinematics⟩

end ChaplyginBlowup.Acoustic
