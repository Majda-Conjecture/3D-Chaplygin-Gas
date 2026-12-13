import ChaplyginBlowup.ActualSecondPacketRadialState
import ChaplyginBlowup.OuterPositivePacketProfileParent

/-! The positive activation clock and radial reserve of the actual parent of
the third packet. Its physical time is retained in the finite profile inverse. -/

noncomputable section
open Set InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- Both inverse tolerances, the physical second activation and the state
bounds belong to this pair of exact layers and this one radial cap. -/
structure ThirdPacketParentBounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) (bLin bStar : ℕ) (hLin : 5 ≤ bLin)
    {μ z : ℝ} (first : ExactOuterLayer μ z 1) (next : ExactOuterLayer μ z 2)
    (cap : Ioc (0:ℝ) 1) (δ seedTime R : ℝ) : Prop where
  coupling_steps : |first.coupling-1| ≤ 22*(outerFrameScale z 0 ^ 4)⁻¹ ∧
    |next.coupling/first.coupling-1| ≤ 22*(outerFrameScale z 1 ^ 4)⁻¹
  selected_cap : cap = secondPacketReservedCap basis bLin bStar hLin
  first_activation : μ*first.target = outerSlowWidth z 0
  activation_floor : outerSlowWidth (outerFastScale z 1) 0 ≤ μ*next.target
  inverse_activation : (μ*next.target)⁻¹ ≤ outerShearSize z 2
  mach_le_one : μ ≤ 1
  seed_time_le_one : seedTime ≤ 1
  radius_ge_one : 1 ≤ R
  radius_upper : R ≤ Real.exp ((outerFastScale z 1)^2)
  radial : SecondPacketRadialState next cap δ (secondPacketPrefixRadialTolerance basis bLin hLin)
    (secondPacketReservedCap_spec basis bLin bStar hLin).choose

/-- The positive activation is the target prescribed by the previous exact
layer. Its admissible lower bound follows from the original seed clock. -/
def ThirdPacketParentBounds.scheduledActivation
    {ι : Type*} [Fintype ι] [DecidableEq ι] {basis : OrthonormalBasis ι ℝ AcousticFibre}
    {bLin bStar : ℕ} {hLin : 5 ≤ bLin} {μ z δ seedTime R : ℝ} {cap : Ioc (0:ℝ) 1}
    {first : ExactOuterLayer μ z 1} {next : ExactOuterLayer μ z 2}
    (parent : ThirdPacketParentBounds basis bLin bStar hLin first next cap δ seedTime R)
    (target : next.target = first.nextPacketTarget) : PacketActivationTime (outerFastScale z 1) :=
  ⟨μ*first.nextPacketTarget,parent.activation_floor.trans_eq (congrArg (μ*·) target)⟩

/-- The logarithmic cost of the preceding flow in the local fast scale. -/
theorem outer_packet_flow_cost_le_square {z : ℝ} {n : ℕ} (C : ℝ)
    (hv : 1 ≤ outerFastScale z n) :
    C*(1+Real.log (outerLayerFrequency z n)) ≤ max C 0*(1+(outerFastScale z n)^2) := by
  let v := outerFastScale z n
  change C*(1+Real.log (Real.exp (v^(3/2:ℝ)))) ≤ max C 0*(1+v^2)
  rw [Real.log_exp]
  have p : v^(3/2:ℝ) ≤ v^2 := by
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (3/2:ℝ) ≤ 2)
  exact mul_le_mul (le_max_left _ _) (add_le_add le_rfl p)
    (add_nonneg zero_le_one (Real.rpow_nonneg (zero_le_one.trans hv) _)) (le_max_right _ _)

/-- The original second activation, signed center gradient and closed state
supply the finite prefix inverse on the third packet's own particle family. -/
theorem ThirdPacketParentBounds.center_on_next_window
    {ι : Type*} [Fintype ι] [DecidableEq ι] {basis : OrthonormalBasis ι ℝ AcousticFibre}
    {bLin bStar : ℕ} {hLin : 5 ≤ bLin} {μ z δ R Bflow Cnext B cost seedTime absolute ζ : ℝ}
    {cap : Ioc (0:ℝ) 1} {first : ExactOuterLayer μ z 1} {next : ExactOuterLayer μ z 2}
    {q : ℕ} {Φ : ℝ → Space ≃ₜ Space}
    (parent : ThirdPacketParentBounds basis bLin bStar hLin first next cap δ seedTime R)
    (hμ : 0 < μ) (scales : FirstChildActivationScales (outerFastScale z 1) ζ)
    (step : ExactOuterLayerUpdate q B cost first next)
    (window : OuterParentOnNextWindow next first.nextPacketStop R Bflow Cnext Φ)
    (curvature : SlowPacketHistoryCurvature μ (μ*first.nextPacketStop) seedTime absolute 1 next.flow)
    (history : OuterPacketPositiveRayHistory next seedTime absolute Φ)
    (signed : ∀ E : Space →L[ℝ] Space, ‖E‖ ≤ 1 →
      ⟪(next.parentGradient+E) next.normal,next.normal⟫_ℝ ≤ -1 ∧
        ‖next.parentGradient+E‖ ≤ ζ*outerShearSize z 2 ∧
        spatialMatrixFrobeniusNorm (next.parentGradient+E) ≤ ζ*outerShearSize z 2) :
    FirstChildSecondCenterData (positivePacketParent next) first.nextPacketStop R Bflow Cnext
      seedTime absolute 1 ζ Φ (parent.scheduledActivation step.nextTarget) := by
  obtain ⟨origin,gradient⟩ := window.center_on_physical_particles hμ step
  refine ⟨window.positive_profile_particles hμ curvature history,?_,origin,gradient,parent.radial.state,?_⟩
  · exact ⟨congrArg (μ*·) step.nextTarget,scales.2.1,scales.2.2.1,parent.inverse_activation,signed⟩
  · exact next_finite_prefix_state_of_parent_margins scales.1 window.solves.positiveTime parent.radial.state

end ChaplyginBlowup.Seed
