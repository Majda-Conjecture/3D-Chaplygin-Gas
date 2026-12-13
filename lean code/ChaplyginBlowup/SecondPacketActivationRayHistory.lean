import ChaplyginBlowup.SlowParticleHistoryEndpointFamily
import ChaplyginBlowup.RayParticleActivation
import ChaplyginBlowup.FirstChildSecondPacketParticleHistory

/-! The second packet uses the cross product of the first child's actual
normal and polarization, pulled back and normalized at its own target. -/

noncomputable section
open Set InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- Matrix evolution on the full next window and the endpoint problem
on the preceding positive history, with the manuscript's single normal. -/
def SecondPacketActivationRayHistory {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  let S := μ*child.nextPacketStop
  let L := μ*child.target
  let X := slowParticleMap μ Φ
  let n := EulerPacketCrossProduct.cross child.normal child.amplitudeDirection
  let m₀ := particleFlowActivationCovector X (L,0) n
  SlowParticleRayMatrices μ S child.flow Φ ∧ SlowParticleRayMatrices μ L child.flow Φ ∧
    ‖n‖ = 1 ∧ ‖m₀‖ = 1 ∧
    transportedPhaseCovector X m₀ (L,0) = ‖(velocityJacobian X (L,0)).adjoint n‖⁻¹ • n ∧
    ∃ hn : m₀ ≠ 0, SlowParticleHistoryEndpointFamily μ L child.flow Φ m₀ hn

theorem FirstChildOnNextPacketWindow.activation_ray_history
    {μ z U R Bflow Cnext seedTime absolute budget absPhys budgetPhys : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (physical : ExactPhysicalPacketCurvature U absPhys budgetPhys child.flow)
    (regular : ClosedSlabFlowRegularity child.nextPacketStop (fun w => Φ w.1 w.2) (Function.uncurry child.flow.v))
    (init : ∀ a, Φ 0 a = a) (hμ : 0 < μ)
    (action : SlowParticleHistoryAction μ (μ*child.target) seedTime absolute budget child.flow Φ) :
    SecondPacketActivationRayHistory child Φ := by
  unfold SecondPacketActivationRayHistory
  intro S L X n m₀
  obtain ⟨positive,next,_lower,_upper,past,inside,_data⟩ := window
  have toPhysical (t : ℝ) : μ*t/μ = t := by field_simp
  have full : SlowParticleRayMatrices μ S child.flow Φ :=
    physical.slow_ray_matrices regular init hμ (mul_pos hμ ((positive.trans next).trans past)) inside.le
      (le_of_eq (toPhysical _))
  have hL : 0 < L := mul_pos hμ positive
  have short : SlowParticleRayMatrices μ L child.flow Φ :=
    physical.slow_ray_matrices regular init hμ hL inside.le
      ((toPhysical child.target).le.trans (next.le.trans past.le))
  have frame := EulerPacketMovingFrame.frame_orthonormal child.normal child.amplitudeDirection
    (by rw [real_inner_self_eq_norm_sq,child.normalUnit]; norm_num)
    (by rw [real_inner_self_eq_norm_sq,child.amplitudeUnit]; norm_num) child.perpendicular
  have hn : ‖n‖ = 1 := by simpa [n,EulerPacketMovingFrame.frame] using frame.norm_eq_one (2 : Fin 3)
  have nz : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have unit : IsUnit (velocityJacobian X (L,0)) := (short.2.2 (0:Space) L ⟨hL.le,le_rfl⟩).1
  have normM : ‖m₀‖ = 1 := particleFlowActivationCovector_norm unit nz
  have nm : m₀ ≠ 0 := norm_ne_zero_iff.mp (normM.trans_ne one_ne_zero)
  exact ⟨full,short,hn,normM,transportedPhaseCovector_activation unit n,nm,
    short.history_endpoint_family action m₀ nm⟩

end ChaplyginBlowup.Seed
