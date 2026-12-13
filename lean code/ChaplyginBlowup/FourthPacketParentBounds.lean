import ChaplyginBlowup.ThirdPacketParentBounds
import ChaplyginBlowup.ExactOuterNextWindowRadialReserve
import ChaplyginBlowup.PositivePacketCouplingHistory

/-! The radial inverse margins of the third Newton solution on the fourth packet window. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Helmholtz Ray

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second layer's reserve plus the measured third increment, both on the
original Mach scale. -/
def fourthPacketRadialBudget (basis : OrthonormalBasis ι ℝ AcousticFibre) (bLin bStar : ℕ)
    (hLin : 5 ≤ bLin) (μ δ allowance : ℝ) : ℝ :=
  3*((secondPacketReservedCap basis bLin bStar hLin : Ioc (0:ℝ) 1):ℝ)+(δ+allowance)*μ^2

structure FourthPacketParentBounds (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin) {μ z : ℝ} (second : ExactOuterLayer μ z 2)
    (third : ExactOuterLayer μ z 3) (δ allowance S R : ℝ) : Prop where
  coupling_history : OuterPacketCouplingHistory third
  target : third.target = second.nextPacketTarget
  activation_floor : outerSlowWidth (outerFastScale z 2) 0 ≤ μ*third.target
  inverse_activation : (μ*third.target)⁻¹ ≤ outerShearSize z 3
  mach_le_one : μ ≤ 1
  seed_time_le_one : S ≤ 1
  radius_ge_one : 1 ≤ R
  radius_upper : R ≤ Real.exp ((outerFastScale z 2)^2)
  radial_nonneg : 0 ≤ fourthPacketRadialBudget basis bLin bStar hLin μ δ allowance
  density : fourthPacketRadialBudget basis bLin bStar hLin μ δ allowance ≤ annularDensityThreshold*(1/2)/4
  inverses : 21*fourthPacketRadialBudget basis bLin bStar hLin μ δ allowance ≤
    min (min (secondPacketPrefixRadialTolerance basis bLin hLin) 1) (secondPacketReservedCap_spec basis bLin bStar hLin).choose
  radial : SeedSpatialRadialEnvelope third.nextPacketStop
    (ENNReal.ofReal (fourthPacketRadialBudget basis bLin bStar hLin μ δ allowance)) third.flow
  state : ∀ w ∈ Icc (0:ℝ) third.nextPacketStop ×ˢ (univ : Set Space),
    let c := (third.flow.ρ w.1 w.2)⁻¹
    (1/2:ℝ)+2*(1/64) ≤ c ∧ c ≤ 2-2*(1/64) ∧
      ‖third.flow.v w.1 w.2‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c

variable {basis : OrthonormalBasis ι ℝ AcousticFibre} {bLin bStar : ℕ} {hLin : 5 ≤ bLin}
  {μ z δ allowance S R : ℝ} {first : ExactOuterLayer μ z 1} {second : ExactOuterLayer μ z 2}
  {third : ExactOuterLayer μ z 3}

/-- Both inverse tests use the actual undoubled third increment measured at
the seed time. Restriction to the next packet only reduces the fourth moment. -/
theorem ThirdPacketParentBounds.on_fourth_window
    {cap : Ioc (0:ℝ) 1} {R₂ B₂ C₂ B₃ C₃ B cost aw err : ℝ} {q k : ℕ}
    {Φ Ψ : ℝ → Space ≃ₜ Space} {Z : SpaceTime → SoundState}
    (parent : ThirdPacketParentBounds basis bLin bStar hLin first second cap δ S R₂)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (share : 0 ≤ allowance) (hz : 1 ≤ z)
    (window : OuterParentOnNextWindow second first.nextPacketStop R₂ B₂ C₂ Φ)
    (step : ExactOuterLayerUpdate q B cost second third)
    (slab : OuterParentOnNextWindow third second.nextPacketStop R B₃ C₃ Ψ)
    (sol : ClosedSeedNewtonSolution Z second.nextPacketStop aw R err k) (same : third.flow = sol.flow)
    (clock : μ*first.nextPacketStop ≤ S) (increment : (δ+allowance)*μ^2 ≤ 3*(cap:ℝ))
    (hR : 1 ≤ R) (radius : R ≤ Real.exp ((outerFastScale z 2)^2))
    (invTime : (μ*third.target)⁻¹ ≤ outerShearSize z 3)
    (couplings : OuterPacketCouplingHistory third)
    (meas : Measurable step.envelope) (anti : AntitoneOn step.envelope (Ioi 0))
    (mixed : let ν := (volume : Measure ℝ).restrict (Ioi 0)
      eLpNorm step.envelope 1 ν+(ENNReal.ofReal (S/μ))^(3/4:ℝ)*eLpNorm step.envelope 4 ν ≤
        ENNReal.ofReal (allowance*μ^2)) :
    FourthPacketParentBounds basis bLin bStar hLin second third δ allowance S R := by
  let d := fourthPacketRadialBudget basis bLin bStar hLin μ δ allowance
  have eq : d = 3*(cap:ℝ)+(δ+allowance)*μ^2 := by
    unfold d fourthPacketRadialBudget
    rw [parent.selected_cap]
  have reserve : d ≤ 6*(cap:ℝ) := by rw [eq]; linarith only [increment]
  rw [parent.selected_cap] at reserve
  obtain ⟨density,both⟩ := (secondPacketReservedCap_spec basis bLin bStar hLin).choose_spec.2.2.2 d reserve
  have non : 0 ≤ d := by
    rw [eq]
    exact add_nonneg (mul_nonneg (by norm_num) cap.property.1.le) (mul_nonneg (add_nonneg hδ share) (sq_nonneg μ))
  have restriction : third.nextPacketStop ≤ S/μ := (le_div_iff₀ hμ).mpr
    ((mul_comm _ μ).trans_le ((mul_le_mul_of_nonneg_left
      (slab.stop_inside.le.trans window.stop_inside.le) hμ.le).trans clock))
  have raw := spatial_radial_envelope_on_next_packet_window step window.solves slab.stop_inside
    restriction parent.radial.radial meas anti mixed
  have radial : SeedSpatialRadialEnvelope third.nextPacketStop (ENNReal.ofReal d) third.flow := by
    rw [eq,add_mul,← add_assoc,ENNReal.ofReal_add (add_nonneg
      (mul_nonneg (by norm_num) cap.property.1.le) (mul_nonneg hδ (sq_nonneg _))) (mul_nonneg share (sq_nonneg _))]
    exact raw
  have scale : 1 ≤ outerFastScale z 1 := one_le_pow₀ hz
  have floor := (outerSlowWidth_zero_at_fastScale_le scale 1).trans (parent.activation_floor.trans
    (mul_le_mul_of_nonneg_left (window.advance.le.trans_eq step.nextTarget.symm) hμ.le))
  refine ⟨couplings,step.nextTarget,floor,invTime,parent.mach_le_one,parent.seed_time_le_one,hR,radius,
    non,density,both,radial,?_⟩
  rw [same] at radial ⊢
  exact sol.strict_state_of_radial_budget slab.stop_inside.le non
    (by linarith only [density,annularDensityThreshold_le_half]) radial

def FourthPacketParentBounds.scheduledActivation
    (parent : FourthPacketParentBounds basis bLin bStar hLin second third δ allowance S R) :
    PacketActivationTime (outerFastScale z 2) :=
  ⟨μ*third.target,parent.activation_floor⟩

theorem FourthPacketParentBounds.center_on_next_window {Bflow C B cost H ζ : ℝ}
    {Φ : ℝ → Space ≃ₜ Space} {q : ℕ}
    (parent : FourthPacketParentBounds basis bLin bStar hLin second third δ allowance S R)
    (hμ : 0 < μ) (scales : FirstChildActivationScales (outerFastScale z 2) ζ)
    (step : ExactOuterLayerUpdate q B cost second third)
    (window : OuterParentOnNextWindow third second.nextPacketStop R Bflow C Φ)
    (curvature : SlowPacketHistoryCurvature μ (μ*second.nextPacketStop) S H 1 third.flow)
    (history : OuterPacketPositiveRayHistory third S H Φ)
    (signed : ∀ E : Space →L[ℝ] Space, ‖E‖ ≤ 1 →
      ⟪(third.parentGradient+E) third.normal,third.normal⟫_ℝ ≤ -1 ∧
        ‖third.parentGradient+E‖ ≤ ζ*outerShearSize z 3 ∧
        spatialMatrixFrobeniusNorm (third.parentGradient+E) ≤ ζ*outerShearSize z 3) :
    FirstChildSecondCenterData (positivePacketParent third) second.nextPacketStop R Bflow C
      S H 1 ζ Φ parent.scheduledActivation := by
  obtain ⟨origin,gradient⟩ := window.center_on_physical_particles hμ step
  refine ⟨window.positive_profile_particles hμ curvature history,?_,origin,gradient,parent.state,?_⟩
  · exact ⟨rfl,scales.2.1,scales.2.2.1,parent.inverse_activation,signed⟩
  · exact next_finite_prefix_state_of_parent_margins scales.1 window.solves.positiveTime parent.state

end ChaplyginBlowup.Seed
