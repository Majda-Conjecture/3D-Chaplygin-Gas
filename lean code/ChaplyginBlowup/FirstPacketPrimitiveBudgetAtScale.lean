import ChaplyginBlowup.FirstPacketCommonPrimitiveScale
import ChaplyginBlowup.FirstPacketPrimitiveBudget

/-! The explicit costs of an actual completed first packet fit C*z on
the selected seed schedule. The exponent precedes Mach and all witnesses. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray

theorem exists_first_packet_primitive_budget_at_scale (N : ℕ)
    {Rm L Cf Cw Cpacket Cder Bparent C₁ : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw)
    (hCpacket : 0 ≤ Cpacket) (hCder : 0 ≤ Cder) (hBparent : 0 ≤ Bparent) (hC₁ : 0 ≤ C₁) :
    ∃ Cprofile : ℝ, 1 ≤ Cprofile ∧ ∀ {μ : ℝ} {v : SpaceTime → Space}, 0 < μ → μ ≤ 1 →
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let G := 1+(1+Rm)*Real.log (X^L)
      let K := Real.exp (Cf*G)
      let ℓ := Real.exp (-8*z)
      let Pparent := Real.exp (Bparent*G)
      ∀ ray : FirstOuterRayPhysicalFlow μ S ℓ K v,
        7 ≤ X → T ≤ 6*X^(-(498:ℝ))/μ → ray.data.Θ ≤ 4*X^2 →
        ray.data.hchild = outerShearSize z 1 →
        ∀ {R Hb rb Ab H r A Ljet Hp rp Ap : ℝ}, 1 ≤ R →
          1 ≤ Hb → 1 ≤ rb → 0 ≤ Ab → Real.log Hb+Real.log rb+Ab ≤ Cw*G →
          1 ≤ H → 1 ≤ r → 0 ≤ A → 1 ≤ Ljet →
          Real.log H+Real.log r+A+Real.log Ljet ≤ Cder*(1+Real.log (1+T)+Cf*G+Cw*G) →
          1 ≤ Hp → 1 ≤ rp → 0 ≤ Ap → Real.log Hp+Real.log rp+Ap ≤ Cpacket*(G+8*z) →
          let θ := (2*(((N+1:ℕ):ℝ)+1))⁻¹
          let Aall := A+Ap+(Ab+θ*(1+Ab))
          let rall := r*rp*(2*rb)
          let Bc := 1+Sobolev.angularFourierFactor*Hb*((2*rb)^2*
            Real.exp (C₁*(1+Ab)*3^16*(θ⁻¹)^15))
          let H₀ := ‖soundFibreEquiv.toContinuousLinearMap‖*(μ*Hp)
          let H₂ := (Real.sqrt Angle.period*
            (((volume : Measure Space) (Metric.closedBall 0 (K*(ℓ/2))))^(1/2:ℝ)).toReal*
            (1+K*(ℓ/2)/R)^(5/4:ℝ))*H₀
          let Peak := 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀
          let Jprop := K^2*(560*ray.data.Θ^10/ray.data.ε)
          let ΞA := 1+Aall+Real.log Pparent
          let primitives : List ℝ :=
            [T,6*K^3,H,1+H,Ljet,rall,Peak,Bc,Pparent,Jprop,2,H₀,H₂,H*profileTimeFactor Ljet (N+1)]
          let Ξ := ΞA+Real.log (1+(primitives.map abs).sum)
          ΞA ≤ Cprofile*z ∧ Ξ ≤ Cprofile*z := by
  obtain ⟨E,hE,common⟩ := exists_first_packet_common_primitive_exponent
    hRm hL hCf hCw hCpacket hCder hBparent
  let fixed := 1+4*Sobolev.angularFourierFactor+
    4*Real.sqrt Angle.period*(1+Real.pi*4/3)*‖soundFibreEquiv.toContinuousLinearMap‖+
    ‖soundFibreEquiv.toContinuousLinearMap‖
  let Q := 7+(8+2*C₁*3^16*(2*(((N+1:ℕ):ℝ)+1))^15+
    ((N+1:ℕ):ℝ)+2*((N+1:ℕ):ℝ)^2+Real.log fixed)+Real.log 15
  refine ⟨max 1 ((7+Q)*E),le_max_left _ _,?_⟩
  intro μ v hμ hμ₁ X z S T G K ℓ Pparent ray hX hWindow hTheta hChild
    R Hb rb Ab H r A Ljet Hp rp Ap hR hHb hrb hAb hBg hH hr hA hLjet hDer hHp hrp hAp hPacket
    θ Aall rall Bc H₀ H₂ Peak Jprop ΞA primitives Ξ
  obtain ⟨hG,hU,_payG,payFlow,payBg,payParent,payDer,payPacket,payTime,payPeak,payGram⟩ :=
    common hμ hμ₁ ray hX hWindow hTheta hChild
  have hz : 0 ≤ z := Real.rpow_nonneg ((by norm_num : (0:ℝ) ≤ 7).trans hX) _
  have costs := first_packet_primitive_budget N hC₁ (G := E*z) (K := K) (ℓ := ℓ) (R := R)
    (T := T) (P := Pparent) hU hμ.le hμ₁
    (Real.one_le_exp (mul_nonneg hCf (zero_le_one.trans hG)))
    (by simpa only [K,Real.log_exp] using payFlow) (Real.exp_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hz)) hR
    ray.time_pos.le payTime (Real.one_le_exp (mul_nonneg hBparent (zero_le_one.trans hG)))
    (by simpa only [Pparent,Real.log_exp] using payParent)
    hHb hrb hAb (hBg.trans payBg) hH hr hA hLjet (hDer.trans payDer)
    hHp hrp hAp (hPacket.trans payPacket)
    (by positivity [ray.data.delta_nonneg,ray.data.child_nonneg,ray.data.ray_scale_pos]) payPeak
    (by positivity [ray.data.epsilon_pos]) payGram
  change 1 ≤ Q ∧ ΞA ≤ 7*(E*z) ∧ Ξ ≤ Q*(E*z) at costs
  have upper : (7+Q)*(E*z) ≤ max 1 ((7+Q)*E)*z := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hz
  exact ⟨costs.2.1.trans ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (zero_le_one.trans costs.1)) (zero_le_one.trans hU)).trans upper),
    costs.2.2.trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 7)) (zero_le_one.trans hU)).trans upper)⟩

end ChaplyginBlowup.Seed
