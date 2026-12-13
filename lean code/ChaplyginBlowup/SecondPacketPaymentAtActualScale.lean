import ChaplyginBlowup.SecondPacketGeometryError
import ChaplyginBlowup.OuterRayStageRenewalBudget

/-! The manuscript's unaltered second-packet radius, angle width
and previous frequency pay the geometric error on the fixed Mach scale. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic EulerPacketMovingFrame

theorem second_packet_prescribed_epsilon_bounds {a z : ℝ} (ha : a ∈ Icc (1/2:ℝ) 2) :
    let ε := Real.sqrt (a/outerShearSize z 1)
    Real.exp (-z/2)/2 ≤ ε ∧ ε ≤ 2*Real.exp (-z/2) := by
  intro ε
  have ha₀ : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 1/2).trans ha.1
  have square : (Real.exp (z/2))^2 = Real.exp z := by
    rw [pow_two,← Real.exp_add,add_halves]
  have hscale : ε = Real.sqrt a*Real.exp (-z/2) := by
    change Real.sqrt (a/Real.exp z) = _
    rw [Real.sqrt_div ha₀,← square,Real.sqrt_sq (Real.exp_pos _).le,
      show -z/2 = -(z/2) by ring,Real.exp_neg,div_eq_mul_inv]
  have lower : (1/2:ℝ) ≤ Real.sqrt a := (Real.le_sqrt (by norm_num) ha₀).mpr
    ((by norm_num : (1/2:ℝ)^2 ≤ 1/2).trans ha.1)
  have upper : Real.sqrt a ≤ 2 := (Real.sqrt_le_iff).mpr ⟨zero_le_two,ha.2.trans (by norm_num)⟩
  rw [hscale]
  refine ⟨?_,mul_le_mul_of_nonneg_right upper (Real.exp_pos (-z/2)).le⟩
  rw [show Real.exp (-z/2)/2 = (1/2)*Real.exp (-z/2) by ring]
  exact mul_le_mul_of_nonneg_right lower (Real.exp_pos (-z/2)).le

set_option maxHeartbeats 10000000 in
theorem eventually_second_packet_geometric_payment (Cnext CH Ch : ℝ) (hNext : 0 ≤ Cnext) :
    ∀ᶠ z : ℝ in atTop, ∀ {μ : ℝ}, 0 < μ → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) →
      ∀ a ∈ Icc (1/2:ℝ) 2,
      let G := (96+(Ch+1))*outerShearSize z 0
      let Θ := 4*z^12
      let ε := Real.sqrt (a/outerShearSize z 1)
      let E := (outerLayerFrequency z 0)^(-(1/4):ℝ)
      let ℓ := Real.exp (-8*z^2)
      let P := secondPacketHistoryLabelCap μ z Cnext CH
      let d := E+ℓ*P^36/ε
      (256*(1000000*neighborStabilityConstant))*(ε*Θ*G^2+d)*Θ^60 ≤ ((z^4)^10)⁻¹ := by
  let C := secondPacketHistoryActionConstant CH
  let A := 3+16*(37:ℝ)^3*(1+8*(C+1)*(4*C*(C+1)+1))
  let D := 2+3*((3:ℝ)^16*Cnext)
  let Cgeom := 256*(1000000*neighborStabilityConstant)
  have hCgeom : 0 ≤ Cgeom := by
    dsimp only [Cgeom]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_second_packet_geometry_error_smallness A D (96+(Ch+1)) Cgeom hCgeom]
    with z hz payment
  intro μ hμ mach a ha G Θ ε E ℓ P d
  have hC : 0 ≤ C := by unfold C secondPacketHistoryActionConstant; positivity
  have p₀ : 0 ≤ P := by
    change 0 ≤ 2+secondPacketLowCoefficientCap μ z Cnext*(1+8*(C+1)*(4*C*(C+1)+1))+Real.exp z
    have : 0 ≤ secondPacketLowCoefficientCap μ z Cnext := by unfold secondPacketLowCoefficientCap; positivity
    positivity
  have hJ : P ≤ A*Real.exp (D*z^(7/4:ℝ)) :=
    (second_packet_history_label_cap_growth hz hμ hNext mach CH).2.2
  have Eexact : E = Real.exp (-(1/4:ℝ)*z^(3/2:ℝ)) := by
    change (Real.exp (z^(3/2:ℝ)))^(-(1/4):ℝ) = _
    rw [← Real.exp_mul,mul_comm]
  have hG : G = (96+(Ch+1))*z^4000 := by
    change (96+(Ch+1))*(z^4)^1000 = _
    rw [← pow_mul]
  obtain ⟨lower,upper⟩ := second_packet_prescribed_epsilon_bounds (z := z) ha
  rw [hG,← pow_mul]
  exact payment lower upper Eexact.le p₀ hJ

end ChaplyginBlowup.Seed
