import ChaplyginBlowup.ExactPacketParticleRiccati
import ChaplyginBlowup.ExactPacketSlowHistoryCurvature
import ChaplyginBlowup.OuterCurvatureBudget

/-! Accumulation of the measured physical enthalpy Hessian on one
slow seed clock, including the two faces of every shorter packet slab. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Bounds for the operator norm and the upper quadratic form of the
actual difference of two physical enthalpy Hessians. -/
def PhysicalPacketHessianIncrement (T absolute upper : ℝ) (parent child : Flow) : Prop :=
  ∀ (t : Icc (0:ℝ) T) x,
    let H (f : Flow) := fderiv ℝ (gradient (fun y : Space => (1-((f.ρ t y)⁻¹)^2)/2)) x
    ‖H child-H parent‖ ≤ absolute ∧ ∀ e : Space, ⟪(H child-H parent) e,e⟫_ℝ ≤ upper*‖e‖^2

theorem SlowPacketHistoryCurvature.mono_bounds
    {μ S seedTime absolute budget A B : ℝ} {f : Flow}
    (h : SlowPacketHistoryCurvature μ S seedTime absolute budget f)
    (hA : absolute ≤ A) (hB : budget ≤ B) : SlowPacketHistoryCurvature μ S seedTime A B f := by
  obtain ⟨upper,non,paid,spatial⟩ := h
  exact ⟨upper,non,paid.trans hB,fun t x => ⟨(spatial t x).1.trans hA,(spatial t x).2⟩⟩

theorem SlowPacketHistoryCurvature.add_physical_increment
    {μ S T seedTime absolute budget A K : ℝ} {parent child : Flow}
    (old : SlowPacketHistoryCurvature μ S seedTime absolute budget parent)
    (step : PhysicalPacketHessianIncrement T (μ^2*A) (μ^2*K) parent child)
    (hμ : 0 < μ) (window : μ*T ≤ S) (hK : 0 ≤ K) :
    SlowPacketHistoryCurvature μ (μ*T) seedTime (absolute+A) (budget+seedTime^2*K) child := by
  obtain ⟨upper,non,paid,spatial⟩ := old
  refine ⟨upper+K,add_nonneg non hK,by rw [mul_add]; exact add_le_add paid le_rfl,?_⟩
  intro τ x
  let J (f : Flow) := slowPressureSpatialHessian μ f (τ,x)
  let P (f : Flow) := fderiv ℝ (gradient (fun y : Space => (1-((f.ρ (τ/μ) y)⁻¹)^2)/2)) x
  have delta : J child-J parent = (μ^2)⁻¹ • (P child-P parent) := by
    unfold J P
    rw [slowPressureSpatialHessian_eq_scaled,slowPressureSpatialHessian_eq_scaled,smul_sub]
  have t : (τ:ℝ)/μ ∈ Icc (0:ℝ) T := ⟨div_nonneg τ.2.1 hμ.le,
    (div_le_iff₀ hμ).mpr (by simpa only [mul_comm μ] using τ.2.2)⟩
  obtain ⟨size,sign⟩ := step ⟨τ/μ,t⟩ x
  have base : ‖J parent‖ ≤ absolute ∧ ∀ e : Space, ⟪J parent e,e⟫_ℝ ≤ upper*‖e‖^2 :=
    spatial ⟨τ,τ.2.1,τ.2.2.trans window⟩ x
  have invNon := inv_nonneg.mpr (sq_nonneg μ)
  have cancel : (μ^2)⁻¹*μ^2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hμ.ne')
  have gain : ‖J child-J parent‖ ≤ A := by
    rw [delta,norm_smul,Real.norm_of_nonneg invNon]
    exact (mul_le_mul_of_nonneg_left size invNon).trans_eq (by rw [← mul_assoc,cancel,one_mul])
  have split : J child = J parent+(J child-J parent) := by abel
  change ‖J child‖ ≤ absolute+A ∧ ∀ e : Space, ⟪J child e,e⟫_ℝ ≤ (upper+K)*‖e‖^2
  refine ⟨split ▸ (norm_add_le _ _).trans (add_le_add base.1 gain),?_⟩
  intro e
  have inc : ⟪(J child-J parent) e,e⟫_ℝ ≤ K*‖e‖^2 := by
    rw [delta,smul_apply,real_inner_smul_left]
    exact (mul_le_mul_of_nonneg_left (sign e) invNon).trans_eq (by rw [← mul_assoc,← mul_assoc,cancel,one_mul])
  calc
    _ = ⟪J parent e,e⟫_ℝ+⟪(J child-J parent) e,e⟫_ℝ := by
      conv_lhs => rw [split]
      rw [add_apply,inner_add_left]
    _ ≤ upper*‖e‖^2+K*‖e‖^2 := add_le_add (base.2 e) inc
    _ = _ := (add_mul _ _ _).symm

/-- Absolute price of a packet with parent gradient bounded by `G` times its
prescribed shear. The constant 36 pays the finite and Newton errors together. -/
def outerPacketHessianCostForGradient (G : ℝ) : ℝ := 2*G*(64*Real.exp 6+1)+36

theorem outerPacketHessianCostForGradient_pos {G : ℝ} (hG : 0 ≤ G) :
    0 < outerPacketHessianCostForGradient G := by
  unfold outerPacketHessianCostForGradient
  positivity

def outerPacketHessianCost : ℝ := 2*(64*Real.exp 6+3)*(64*Real.exp 6+1)+36

theorem outerPacketHessianCost_pos : 0 < outerPacketHessianCost := by
  unfold outerPacketHessianCost
  positivity

/-- The summand in the slow positive Hessian budget of Section 6.5. -/
def outerPacketSignedHessianCost (μ z : ℝ) (n : ℕ) : ℝ :=
  outerPacketHessianCost*(1+μ⁻¹^2)*Real.exp (-(outerFastScale z n))

theorem outerPacketSignedHessianCost_nonneg (μ z : ℝ) (n : ℕ) :
    0 ≤ outerPacketSignedHessianCost μ z n := by
  unfold outerPacketSignedHessianCost
  positivity [outerPacketHessianCost_pos]

/-- Upper quadratic-form charge on the original slow seed clock. The same
gradient constant is used in the absolute and signed comparisons. -/
def outerPacketSignedHessianCostForGradient (G μ z : ℝ) (n : ℕ) : ℝ :=
  outerPacketHessianCostForGradient G*(1+μ⁻¹^2)*Real.exp (-(outerFastScale z n))

theorem outerPacketSignedHessianCostForGradient_nonneg {G : ℝ} (hG : 0 ≤ G) (μ z : ℝ) (n : ℕ) :
    0 ≤ outerPacketSignedHessianCostForGradient G μ z n := by
  unfold outerPacketSignedHessianCostForGradient
  positivity [outerPacketHessianCostForGradient_pos hG]

theorem eventually_outer_packet_signed_hessian_sum_for_gradient {G D δ : ℝ} (hG : 0 ≤ G) (hD : 0 < D) (hδ : 0 < δ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      Summable (outerPacketSignedHessianCostForGradient G μ z) ∧ (∑' j, outerPacketSignedHessianCostForGradient G μ z j) < δ := by
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have budget := eventually_outer_hessian_mach_budget (b := 1) zero_lt_one (div_pos hδ (outerPacketHessianCostForGradient_pos hG)) hD.le
  filter_upwards [grow.eventually budget,self_mem_nhdsWithin] with μ paid positive
  intro z
  have hμ : 0 < μ := positive
  have same : (μ^(-1/D))^(-D) = μ := by
    rw [← Real.rpow_mul hμ.le,show (-1/D)*(-D) = 1 by field_simp [hD.ne'],Real.rpow_one]
  let e (n : ℕ) := Real.exp (-(outerFastScale z n))
  have summable : Summable e := by simpa only [e,z,neg_one_mul] using paid.1
  have raw : (1+μ⁻¹^2)*(∑' n,e n) < δ/outerPacketHessianCostForGradient G := by
    simpa only [e,z,same,neg_one_mul] using paid.2
  refine ⟨summable.mul_left _,?_⟩
  change (∑' n, (outerPacketHessianCostForGradient G*(1+μ⁻¹^2))*e n) < δ
  rw [tsum_mul_left,mul_assoc]
  exact (lt_div_iff₀' (outerPacketHessianCostForGradient_pos hG)).mp raw

theorem eventually_outer_packet_signed_hessian_sum_at_mach {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      Summable (outerPacketSignedHessianCost μ z) ∧ (∑' j, outerPacketSignedHessianCost μ z j) < δ :=
  eventually_outer_packet_signed_hessian_sum_for_gradient
    (G := 64*Real.exp 6+3) (by positivity) hD hδ

end ChaplyginBlowup.Seed
