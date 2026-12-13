import ChaplyginBlowup.OuterPacketSolverScalarCost
import ChaplyginBlowup.FirstPacketNextParentOnActualWindow
import ChaplyginBlowup.SecondPacketSolverFrequency

/-! The second correction's fixed scalar inputs, old radius and mean
radius are paid on the already prescribed exact-parent time window. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic Helmholtz

set_option maxHeartbeats 20000000 in
theorem exists_positive_packet_exact_solver_scalar_cost
    (Cinv Csolver η ε Er : ℝ) (hη : 0 < η) (hε : 0 < ε) (gradientCost : ℝ) (hGradCost : 0 ≤ gradientCost) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ᶠ z : ℝ in atTop,
    ∀ {μ U Rprev Rmean Bflow Cnext : ℝ} {child : ExactOuterLayer μ z 1},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → μ*U ≤ 1 →
      outerSlowWidth z 0 ≤ μ*child.target →
      Rprev ≤ Real.exp (Er*z^2) → Rmean ≤ Real.exp (Er*z^2) →
      FirstChildOnNextPacketWindow child U Rprev Bflow Cnext →
      let T := child.nextPacketStop
      let Jold := μ*(gradientCost*outerShearSize z 1)
      let Pfast := 2*(64*Real.exp 6+1)*μ*outerShearSize z 2
      ∃ P₀ : ℝ,
        2 ≤ P₀ ∧ T ≤ P₀ ∧ Csolver ≤ P₀ ∧ Cinv ≤ P₀ ∧ η⁻¹ ≤ P₀ ∧
        massEstimateConstant ≤ P₀ ∧ Jold+Pfast+2 ≤ P₀ ∧
        Rprev ≤ P₀^276 ∧ Rmean ≤ P₀^276 ∧ P₀^276 ≤ Real.exp (E*z^2) ∧
        T⁻¹ ≤ Real.exp (E*z^2) ∧ ε⁻¹ ≤ Real.exp (E*z^2) ∧ (64:ℝ) ≤ Real.exp (E*z^2) ∧
        1+((5:ℝ)/4-1)⁻¹+(1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ) ≤ Real.exp (E*z^2) ∧
        Real.log η⁻¹ ≤ E*z^2 ∧ Real.log (ε/8)⁻¹ ≤ E*z^2 := by
  obtain ⟨E,hE,pay⟩ := exists_outer_packet_exact_solver_scalar_cost Cinv Csolver η ε Er gradientCost
    hη hε hGradCost
  refine ⟨E,hE,?_⟩
  filter_upwards [eventually_ge_atTop (1992:ℝ)] with z large
  intro μ U Rprev Rmean Bflow Cnext child hμ hμ₁ mach clock floor prev mean window
  have hz : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 1992).trans large
  have weaker : μ⁻¹ ≤ Real.exp (z^2) := mach.trans (Real.exp_le_exp.mpr
    ((div_le_self (Real.rpow_nonneg (zero_le_one.trans hz) _) (by norm_num)).trans (by
      simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (3:ℝ)/2 ≤ 2))))
  have low := floor.trans (mul_le_mul_of_nonneg_left (window.2.1.le.trans window.2.2.2.2.1.le) hμ.le)
  have high := (mul_le_mul_of_nonneg_left window.2.2.2.2.2.1.le hμ.le).trans clock
  exact pay 0 (z := z) hμ hμ₁ large weaker low high prev mean

set_option maxHeartbeats 20000000 in
theorem exists_second_packet_exact_solver_scalar_cost
    (Cinv Csolver η ε Er : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ᶠ z : ℝ in atTop,
    ∀ {μ U Rprev Rmean Bflow Cnext : ℝ} {child : ExactOuterLayer μ z 1},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → μ*U ≤ 1 →
      μ*child.target = outerSlowWidth z 0 →
      Rprev ≤ Real.exp (Er*z^2) → Rmean ≤ Real.exp (Er*z^2) →
      FirstChildOnNextPacketWindow child U Rprev Bflow Cnext →
      let T := child.nextPacketStop
      let Jold := μ*((64*Real.exp 6+3)*outerShearSize z 1)
      let Pfast := 2*(64*Real.exp 6+1)*μ*outerShearSize z 2
      ∃ P₀ : ℝ,
        2 ≤ P₀ ∧ T ≤ P₀ ∧ Csolver ≤ P₀ ∧ Cinv ≤ P₀ ∧ η⁻¹ ≤ P₀ ∧
        massEstimateConstant ≤ P₀ ∧ Jold+Pfast+2 ≤ P₀ ∧
        Rprev ≤ P₀^276 ∧ Rmean ≤ P₀^276 ∧ P₀^276 ≤ Real.exp (E*z^2) ∧
        T⁻¹ ≤ Real.exp (E*z^2) ∧ ε⁻¹ ≤ Real.exp (E*z^2) ∧ (64:ℝ) ≤ Real.exp (E*z^2) ∧
        1+((5:ℝ)/4-1)⁻¹+(1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ) ≤ Real.exp (E*z^2) ∧
        Real.log η⁻¹ ≤ E*z^2 ∧ Real.log (ε/8)⁻¹ ≤ E*z^2 := by
  obtain ⟨E,hE,build⟩ := exists_positive_packet_exact_solver_scalar_cost Cinv Csolver η ε Er hη hε
    (64*Real.exp 6+3) (by positivity)
  refine ⟨E,hE,?_⟩
  filter_upwards [build] with z pay
  intro μ U Rprev Rmean Bflow Cnext child hμ hμ₁ mach clock start
  exact pay hμ hμ₁ mach clock start.ge

end ChaplyginBlowup.Seed
