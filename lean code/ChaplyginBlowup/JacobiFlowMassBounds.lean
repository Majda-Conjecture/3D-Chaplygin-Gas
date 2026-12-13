import ChaplyginBlowup.JacobiMassBound
import ChaplyginBlowup.LagrangianFlowBounds

/-! Quantitative inverse Piola bounds from the true flow and positive mass. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Interval

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 1900000 in
theorem sqrtMass_inverseFlowJacobian_norm_le_of_contDiffTwo {T C K : ℝ} (hT : 0 ≤ T) (hC : 0 < C) (hK : 0 ≤ K)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0,a) = a) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hρ₀ : ∀ a, ρ (0,a) ≤ C)
    {B : ℝ → ℝ} (hB : IntervalIntegrable B volume 0 T)
    (hγ : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t,a))| ≤ B t)
    (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ K) :
    let C₀ := Real.sqrt (C * Real.exp (∫ s in 0..T, B s)) * Real.exp (K * T)
    0 < C₀ ∧ ∀ t ∈ Icc 0 T, ∀ a,
      IsUnit (velocityJacobian X (t,a)) ∧
      0 < lagrangianMass X ρ (t,a) ∧
      ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C₀ := by
  intro C₀
  refine ⟨mul_pos (Real.sqrt_pos.mpr (mul_pos hC (Real.exp_pos _))) (Real.exp_pos _),?_⟩
  intro t ht a
  have hIn (s : ℝ) (hs : s ∈ Icc 0 T) : (s,a) ∈ O := hSlab ⟨hs,mem_univ a⟩
  have hDet := flowDeterminant_pos_of_contDiffTwo hO hU hX hv hmap hflow hinit hIn ht
  have hUnit := flowJacobian_isUnit ((hX.contDiffAt (hO.mem_nhds (hIn t ht))).differentiableAt
    (by norm_num)) hDet.ne'
  obtain ⟨hw,hwb⟩ := lagrangianMass_pos_le_of_flow_of_contDiffTwo hT hO hU hX hv hρ hρpos hmap hflow
    hinit hSlab hρ₀ hB hγ t ht a
  have hI := (flowJacobian_norm_bounds_of_contDiffTwo hO hU hX hv hmap hflow hinit hIn
    (fun s hs => hA (s,a) ⟨hs,mem_univ a⟩) ht).2
  refine ⟨hUnit,hw,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (Real.sqrt_le_sqrt hwb) (hI.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 hK))) (norm_nonneg _) (Real.sqrt_nonneg _)

theorem sqrtMass_inverseFlowJacobian_norm_le {T C K : ℝ} (hT : 0 ≤ T) (hC : 0 < C) (hK : 0 ≤ K)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0,a) = a) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hρ₀ : ∀ a, ρ (0,a) ≤ C)
    {B : ℝ → ℝ} (hB : IntervalIntegrable B volume 0 T)
    (hγ : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t,a))| ≤ B t)
    (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ K) :
    let C₀ := Real.sqrt (C * Real.exp (∫ s in 0..T, B s)) * Real.exp (K * T)
    0 < C₀ ∧ ∀ t ∈ Icc 0 T, ∀ a,
      IsUnit (velocityJacobian X (t,a)) ∧
      0 < lagrangianMass X ρ (t,a) ∧
      ‖Real.sqrt (lagrangianMass X ρ (t,a)) • inverseFlowJacobian X (t,a)‖ ≤ C₀ :=
  sqrtMass_inverseFlowJacobian_norm_le_of_contDiffTwo hT hC hK hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) (hv.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) (hρ.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    hρpos hmap hflow hinit hSlab hρ₀ hB hγ hA

end ChaplyginBlowup.Acoustic
