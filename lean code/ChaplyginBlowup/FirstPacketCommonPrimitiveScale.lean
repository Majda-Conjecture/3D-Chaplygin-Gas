import ChaplyginBlowup.FirstPacketActualParentLogTime
import ChaplyginBlowup.FirstPacketActualParentLowParameter
import ChaplyginBlowup.FirstPacketLowAmplitudeAtScale

/-! The selected seed schedule and its actual first ray pay one common
primitive budget before Mach and before any profile witness is chosen. -/

noncomputable section
open Set EulerPacketMovingFrame
namespace ChaplyginBlowup.Seed
open Acoustic Ray

theorem exists_first_packet_common_primitive_exponent
    {Rm L Cf Cw Cpacket Cder Bparent : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw)
    (hCpacket : 0 ≤ Cpacket) (hCder : 0 ≤ Cder) (hBparent : 0 ≤ Bparent) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ {μ : ℝ} {v : SpaceTime → Space}, 0 < μ → μ ≤ 1 →
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let G := 1+(1+Rm)*Real.log (X^L)
      let K := Real.exp (Cf*G)
      let ℓ := Real.exp (-8*z)
      ∀ ray : FirstOuterRayPhysicalFlow μ S ℓ K v,
        7 ≤ X → T ≤ 6*X^(-(498:ℝ))/μ → ray.data.Θ ≤ 4*X^2 →
        ray.data.hchild = outerShearSize z 1 →
        1 ≤ G ∧ 1 ≤ E*z ∧ G ≤ E*z ∧ Cf*G ≤ E*z ∧ Cw*G ≤ E*z ∧ Bparent*G ≤ E*z ∧
        Cder*(1+Real.log (1+T)+Cf*G+Cw*G) ≤ E*z ∧ Cpacket*(G+8*z) ≤ E*z ∧
        T ≤ Real.exp (E*z) ∧
        8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀ ≤ Real.exp (E*z) ∧
        K^2*(560*ray.data.Θ^10/ray.data.ε) ≤ Real.exp (E*z) := by
  let Cg := 1+4*(1+Rm)*L
  let Egeo := 2088+Real.log (4480*(4:ℝ)^10)+2*(Cf*Cg)+Real.log 16
  let E := 1+Egeo+Cg+Cf*Cg+Cw*Cg+Bparent*Cg+Cder*(2+Cf+Cw)*Cg+Cpacket*(Cg+8)
  have basePos : 0 ≤ Cg ∧ 0 ≤ Egeo := by
    have hg : 0 ≤ Cg := by dsimp only [Cg]; positivity
    refine ⟨hg,?_⟩
    dsimp only [Egeo]
    positivity [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4480*4^10),
      Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)]
  have prices : 1 ≤ E ∧ Egeo ≤ E ∧ Cg ≤ E ∧ Cf*Cg ≤ E ∧ Cw*Cg ≤ E ∧ Bparent*Cg ≤ E ∧
      Cder*(2+Cf+Cw)*Cg ≤ E ∧ Cpacket*(Cg+8) ≤ E := by
    have hd : 0 ≤ Cder*(2+Cf+Cw)*Cg := by positivity
    have hp : 0 ≤ Cpacket*(Cg+8) := by positivity
    dsimp only [E]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [basePos.1,basePos.2,hd,hp,mul_nonneg hCf basePos.1,
        mul_nonneg hCw basePos.1,mul_nonneg hBparent basePos.1]
  refine ⟨E,prices.1,?_⟩
  intro μ v hμ hμ₁ X z S T G K ℓ ray hX hWindow hTheta hChild
  have scale : 1 ≤ X ∧ 1 ≤ z ∧ z^4 = X := by
    have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 7).trans hX
    refine ⟨hx,Real.one_le_rpow hx (by norm_num),?_⟩
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hx)]
    norm_num
  have logScale : 1 ≤ G ∧ G ≤ Cg*z :=
    ⟨le_add_of_nonneg_right (mul_nonneg (by linarith only [hRm])
      (Real.log_nonneg (Real.one_le_rpow scale.1 (zero_le_one.trans hL)))),
      first_packet_logarithmic_scale_le hRm.le (zero_le_one.trans hL) scale.2.1 scale.2.2⟩
  have logTime : Real.log (1+T) ≤ G :=
    first_packet_parent_log_time_le_scale hμ hμ₁ hRm hL ray.time_pos.le hX hWindow
  have hSlowWidth : (X^(498:ℕ))⁻¹ ≤ S := by
    change (X^498)⁻¹ ≤ ((z^4)^498)⁻¹+6*outerSlowWidth z 1
    rw [scale.2.2]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (outerSlowWidth_pos scale.2.1 1).le)
  obtain ⟨_geometryConstant,gram,peak⟩ :=
    PhysicalGeometryData.first_activation_and_gram_le_exp ray.data scale.2.1 scale.2.2
      (Real.one_le_exp (mul_nonneg hCf (zero_le_one.trans logScale.1))) (mul_nonneg hCf basePos.1)
      (by simpa only [K,Real.log_exp,mul_assoc] using mul_le_mul_of_nonneg_left logScale.2 hCf)
      hTheta hSlowWidth ray.start ray.horizon
      (by simpa only [PhysicalGeometryData.time,physicalTime,mul_zero,add_zero] using
        ray.data.time_mem ⟨le_rfl,ray.data.horizon_pos.le⟩)
      (ray.initial_phase_unit ray.data.center)
      (ray.amplitude_radius.trans_le (Real.exp_le_one_iff.mpr (by linarith only [scale.2.1]))) hChild
  rcases prices with ⟨hE,payGeo,payG,payFlow,payBg,payParent,payDer,payPacket⟩
  have pay {c : ℝ} (hc : c ≤ E) : c*z ≤ E*z :=
    mul_le_mul_of_nonneg_right hc (zero_le_one.trans scale.2.1)
  have scalarPay {c : ℝ} (hc : 0 ≤ c) (hPrice : c*Cg ≤ E) : c*G ≤ E*z :=
    (mul_le_mul_of_nonneg_left logScale.2 hc).trans (by simpa only [mul_assoc] using pay hPrice)
  refine ⟨logScale.1,one_le_mul_of_one_le_of_one_le hE scale.2.1,
    logScale.2.trans (pay payG),scalarPay hCf payFlow,scalarPay hCw payBg,scalarPay hBparent payParent,
    ?_,?_,?_,peak.trans (Real.exp_le_exp.mpr (pay payGeo)),
    gram.trans (Real.exp_le_exp.mpr (pay payGeo))⟩
  case refine_1 =>
    have hInput : 1+Real.log (1+T)+Cf*G+Cw*G ≤ (2+Cf+Cw)*G :=
      by nlinarith only [logTime,logScale.1]
    exact (mul_le_mul_of_nonneg_left hInput hCder).trans
      (by simpa only [mul_assoc] using scalarPay (by positivity : 0 ≤ Cder*(2+Cf+Cw)) payDer)
  case refine_2 =>
    exact (mul_le_mul_of_nonneg_left (show G+8*z ≤ (Cg+8)*z by linarith only [logScale.2]) hCpacket).trans
      (by simpa only [mul_assoc] using pay payPacket)
  case refine_3 =>
    have hPositive : 0 < 1+T := by linarith only [ray.time_pos]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (((Real.log_le_iff_le_exp hPositive).mp logTime).trans
        (Real.exp_le_exp.mpr (logScale.2.trans (pay payG))))

end ChaplyginBlowup.Seed
