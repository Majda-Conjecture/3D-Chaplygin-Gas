import ChaplyginBlowup.ClosedPacketHessianAfterNewton
import ChaplyginBlowup.FirstPacketNewtonHessianAccuracy
import ChaplyginBlowup.FirstPacketPreparedCurvatureBounds
import ChaplyginBlowup.PreparedPacketResidualGeneralSoundFrequency

/-! The two different Hessian bounds on the corrected first packet.
Only the upper quadratic form is multiplied by the Jacobi time factor. -/

noncomputable section
open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Spatial enthalpy of the physical density on every closed-time slice,
with separate constants for the operator norm and one-sided time margin. -/
def ExactPacketEnthalpyBounds (T absolute timeBudget : ℝ) (f : Flow) : Prop :=
  ∃ upper : ℝ, 0 ≤ upper ∧ upper*T^2/Real.pi^2 ≤ timeBudget ∧
    ∀ (t : Icc (0:ℝ) T) x,
      let H := fderiv ℝ (gradient (fun y : Space => (1-((f.ρ t y)⁻¹)^2)/2)) x
      ‖H‖ ≤ absolute ∧ ∀ e : Space, ⟪H e,e⟫_ℝ ≤ upper*‖e‖^2

/-- Retain the free signed tolerance at the original sound frequency. -/
theorem ClosedSeedNewtonSolution.exact_enthalpy_with_first_packet_tolerance
    {T μ X z C R Dq η : ℝ} {N q : ℕ} {Z : SpaceTime → SoundState}
    (correction : ClosedSeedNewtonSolution Z T (5/4) R ((outerLayerFrequency z 0)^(-(N:ℝ)+Dq)) q)
    (hq : 2 ≤ q) (order : Dq+(q:ℝ)+20 ≤ N) (hμ : 0 < μ)
    (hX : 1 ≤ X) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hη : 0 < η) (parent : (C*μ^2)*T^2/Real.pi^2 ≤ η)
    (smooth : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space)))
    (prepared : FirstPacketPreparedCurvature T μ X z C η Z) :
    ExactPacketEnthalpyBounds T
      ((C+2*C*(64*Real.exp 6+1)+3)*(μ^2*X^1000*Real.exp z)) (2*η) correction.flow := by
  let freq := outerLayerFrequency z 0
  let Y := Real.exp (z^(3/2:ℝ)/4)
  let err := freq^(-(N:ℝ)+Dq)
  obtain ⟨hY,scale,mach,time,massGate,tailGate,_fixedParent,lead,tail,K,hLead,leadTime,hTail,tailPay,hK,kPay,spatial⟩ := prepared
  have freqPay : 1 ≤ freq := (one_le_pow₀ (one_le_two.trans hY)).trans_eq scale
  obtain ⟨herr,small,accuracy⟩ := packet_newton_hessian_accuracy_of_retained_order hY scale order
  let loss := (16*K+18)*err
  obtain ⟨lossTime,physical⟩ := correction.first_packet_hessian_after_correction hq (by norm_num) hK herr small
    hμ hY scale mach kPay accuracy time smooth spatial
  have hY₁ : 1 ≤ Y := one_le_two.trans hY
  have hY₀ := zero_le_one.trans hY₁
  have remainder := preparedPacket_residual_margins_of_quarter_frequency_with_sound_lower
    (B := 0) (Cmass := 0) (Cmom := 0) (jacobian := 0) (d := 1) freqPay hY₁ scale
    hη massGate tailGate zero_lt_one (by simpa using hY₁)
    correction.solves.positiveTime.le time hY₀ le_rfl hY₀ le_rfl hY₀ le_rfl hY₀ hTail tailPay 6 le_rfl
  have tailTime := remainder.2.2.2
  have tiny : Y⁻¹ ≤ η/8 := by
    have gate : 8*Y⁻¹ ≤ η := (div_eq_mul_inv (8:ℝ) Y).symm.le.trans tailGate
    linarith only [gate]
  let upper := C*μ^2+lead+tail*(freq⁻¹+(freq^2)⁻¹)+loss
  have upper₀ : 0 ≤ upper := by
    have hf₀ : 0 ≤ freq := zero_le_one.trans freqPay
    change 0 ≤ err at herr
    dsimp only [upper,loss]
    positivity
  have upperTime : upper*T^2/Real.pi^2 ≤ 2*η := calc
    _ = (C*μ^2)*T^2/Real.pi^2+lead*T^2/Real.pi^2+
        tail*(freq⁻¹+(freq^2)⁻¹)*T^2/Real.pi^2+loss*T^2/Real.pi^2 := by dsimp only [upper]; ring
    _ ≤ _ := by linarith only [hη,parent,leadTime,tailTime,show loss*T^2/Real.pi^2 ≤ η/8 from lossTime.trans tiny]
  have payMu : μ^2 ≤ μ^2*X^1000*Real.exp z :=
    (le_mul_of_one_le_right (sq_nonneg μ) (one_le_pow₀ hX)).trans
      (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hX) _)) (Real.one_le_exp hz))
  refine ⟨upper,upper₀,upperTime,?_⟩
  intro t x H
  obtain ⟨absBound,signed⟩ := physical t x
  exact ⟨absBound.trans ((add_le_add le_rfl payMu).trans_eq (by ring)),signed⟩

theorem ClosedSeedNewtonSolution.exact_enthalpy_of_first_prepared_curvature
    {T μ X z C R Dq : ℝ} {N q : ℕ} {Z : SpaceTime → SoundState}
    (correction : ClosedSeedNewtonSolution Z T (5/4) R ((outerLayerFrequency z 0)^(-(N:ℝ)+Dq)) q)
    (hq : 2 ≤ q) (order : Dq+(q:ℝ)+20 ≤ N) (hμ : 0 < μ)
    (hX : 1 ≤ X) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (smooth : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space)))
    (prepared : FirstPacketPreparedCurvature T μ X z C (1/16) Z) :
    ExactPacketEnthalpyBounds T
      ((C+2*C*(64*Real.exp 6+1)+3)*(μ^2*X^1000*Real.exp z)) (1/8) correction.flow := by
  simpa only [show (2:ℝ)*(1/16) = 1/8 by norm_num] using
    correction.exact_enthalpy_with_first_packet_tolerance hq order hμ hX hz hC (by norm_num : (0:ℝ) < 1/16)
      prepared.2.2.2.2.2.2.1 smooth prepared

end ChaplyginBlowup.Seed
