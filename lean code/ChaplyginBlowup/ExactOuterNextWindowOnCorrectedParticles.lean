import ChaplyginBlowup.PacketClosedParentData
import ChaplyginBlowup.SeedClosedNewtonSolution
import ChaplyginBlowup.OuterExactParentClassOnNextWindow
import ChaplyginBlowup.ExactOuterNextPacketWindow
import ChaplyginBlowup.ClosedSlabFlowOnShorterWindow

/-! On any exact successor, use its own frame to shorten its original
Newton slab. Its initialized physical particles and corrected radius
supply all five fields in eq:round7-outer-actual-class-update and the
state's third time grade for the following finite packet. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic

structure OuterParentOnNextWindow {μ z : ℝ} {n : ℕ} (layer : ExactOuterLayer μ z n)
    (U R Bflow Cnext : ℝ) (Φ : ℝ → Space ≃ₜ Space) : Prop where
  target_pos : 0 < layer.target
  advance : layer.target < layer.nextPacketTarget
  delay_lower : outerSlowWidth z n/(2*μ) ≤ layer.nextPacketTarget-layer.target
  delay_upper : layer.nextPacketTarget-layer.target ≤ 2*outerSlowWidth z n/μ
  target_before_stop : layer.nextPacketTarget < layer.nextPacketStop
  stop_inside : layer.nextPacketStop < U
  solves : SolvesOn layer.flow layer.nextPacketStop
  smooth : ContDiffOn ℝ ∞ (fun w : SpaceTime => (layer.flow.v w.1 w.2,(layer.flow.ρ w.1 w.2)⁻¹))
    (Icc 0 layer.nextPacketStop ×ˢ (univ : Set Space))
  initial : ∀ x, Φ 0 x = x
  particles : ClosedSlabFlowRegularity layer.nextPacketStop (fun w => Φ w.1 w.2) (Function.uncurry layer.flow.v)
  forward : ContDiffOn ℝ ∞ (fun w : SpaceTime => Φ w.1 w.2) (Icc 0 layer.nextPacketStop ×ˢ (univ : Set Space))
  inverse : ContDiffOn ℝ ∞ (fun w : SpaceTime => (Φ w.1).symm w.2) (Icc 0 layer.nextPacketStop ×ˢ (univ : Set Space))
  distortion : ∃ K : ℝ, 1 ≤ K ∧ Real.log K ≤ Bflow ∧ ∀ (t : Icc (0:ℝ) layer.nextPacketStop) x,
    ‖velocityJacobian (fun w => Φ w.1 w.2) (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian (fun w => Φ w.1 w.2) (t,x)‖ ≤ K
  scheduled : FirstOuterScheduledPhysicalJets U R (outerFastScale z n) layer.flow Φ
  next_radius : ∀ R' : ℝ, 1 ≤ R' →
    NextPacketParentDerivativeClass layer.nextPacketStop R' (outerFastScale z (n+1)) Cnext layer.flow Φ
  background : PacketClosedBackgroundPaths (target_pos.trans (advance.trans target_before_stop)) layer.flow

/-- The coefficient of the next parent's logarithmic derivative bound is
universal once the preceding state and flow meet the schedule. -/
def packetNextParentDerivativeCost : ℝ :=
  exists_exact_parent_class_on_next_packet_window.choose*(1+packetPhysicalStateCost)

theorem packetNextParentDerivativeCost_pos : 0 < packetNextParentDerivativeCost :=
  mul_pos exists_exact_parent_class_on_next_packet_window.choose_spec.1
    (add_pos zero_lt_one packetPhysicalStateCost_pos)

/-- The finite-order payment in the manuscript scale of this corrected
packet, with the actual coefficient of its logarithmic distortion. -/
def packetNextParentOrderCost (Bflow : ℝ) : ℝ :=
  16*(1+exists_closed_outer_state_flow_scheduled_envelope.choose*(1+(packetPhysicalStateCost+Bflow+3)))

theorem eventually_packetNextParentOrderCost_le (Bflow : ℝ) :
    ∀ᶠ z : ℝ in atTop, ∀ n : ℕ, packetNextParentOrderCost Bflow ≤ (outerFastScale z n)^(1/8:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually
    (eventually_ge_atTop (packetNextParentOrderCost Bflow))] with z hz paid n
  have fast (j : ℕ) : z ≤ outerFastScale z j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (le_self_pow₀ (hz.trans ih) (by decide : (2:ℕ) ≠ 0))
  exact paid.trans (Real.rpow_le_rpow (zero_le_one.trans hz) (fast n) (by norm_num))

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 23000000 in
theorem eventually_exact_outer_next_window_on_corrected_particles :
    ∀ᶠ z : ℝ in atTop, ∀ {μ : ℝ} (_hμ : 0 < μ) {n : ℕ}
      (parent : ExactOuterLayer μ z n) (child : ExactOuterLayer μ z (n+1)),
    let U := parent.nextPacketStop
    let freq := outerLayerFrequency z n
    let G := 1+Real.log freq
    let y := outerFastScale z (n+1)
    ∀ {R Bflow err : ℝ} {q : ℕ} {Z : SpaceTime → SoundState}
      (correction : ClosedSeedNewtonSolution Z U (5/4) R err q) (Φ : ℝ → Space ≃ₜ Space),
    child.flow = correction.flow → child.target = parent.nextPacketTarget → 0 ≤ parent.target →
    1 ≤ R → U ≤ R → R ≤ Real.exp ((outerFastScale z n)^(3/2:ℝ)/4) → 0 ≤ Bflow →
    packetNextParentOrderCost Bflow ≤ y^(1/8:ℝ) →
    PacketClosedParentData U R G (Bflow*G) child.flow Φ →
    OuterParentOnNextWindow child U R (Bflow*G) packetNextParentDerivativeCost Φ := by
  obtain ⟨z₀,hz₀,clock⟩ := exists_exact_outer_next_packet_window_threshold
  filter_upwards [eventually_ge_atTop z₀] with z hz
  intro μ hμ n parent child U freq G y R Bflow err q Z correction Φ same target nonneg
    hR hUR radius hB paid data
  obtain ⟨state,K,hK,logK,initial,regular,forward,inverse,jac,paths⟩ := data
  have fast (j : ℕ) : 1 ≤ outerFastScale z j := by
    induction j with
    | zero => exact one_le_two.trans (hz₀.trans hz)
    | succ j ih => exact one_le_pow₀ ih
  have hy : 1 ≤ y := fast (n+1)
  have pos : 0 < child.target := target.symm ▸ (nonneg.trans_lt (clock hμ hz parent).1)
  have slabEnd : child.target+6*outerSlowWidth z (n+1)/μ = U := by rw [target]; rfl
  obtain ⟨advance,lower,upper,past,inside⟩ := clock hμ hz child
  have short := inside.trans_eq slabEnd
  have shortPos := (pos.trans advance).trans past
  have longPos := correction.solves.positiveTime
  have sol : SolvesOn child.flow U := same.symm ▸ correction.solves
  have smooth : ContDiffOn ℝ ∞ (fun w : SpaceTime => (child.flow.v w.1 w.2,(child.flow.ρ w.1 w.2)⁻¹))
      (Icc 0 U ×ˢ (univ : Set Space)) := same.symm ▸ correction.closedSmooth
  have speed (t : Icc (0:ℝ) U) (x : Space) : ‖child.flow.v t x‖ ≤ 1 := by
    rw [same]
    have h := correction.subsonic t x
    linarith only [h.2.1,h.2.2]
  have price := first_packet_next_scale_log_budget (zero_le_one.trans (fast n)) longPos.le
    hR hUR radius packetPhysicalStateCost_pos.le hB
  let C := packetPhysicalStateCost+Bflow+3
  let C₀ := exists_closed_outer_state_flow_scheduled_envelope.choose
  have hC : 0 ≤ C := by dsimp only [C]; linarith only [packetPhysicalStateCost_pos,hB]
  obtain ⟨_,schedule⟩ := exists_closed_outer_state_flow_scheduled_envelope.choose_spec
  have jets : FirstOuterScheduledPhysicalJets U R y child.flow Φ :=
    schedule
      (f := child.flow) (T := U) (a := 5/4) (R := R) (B := packetPhysicalStateCost*G) (Bflow := Bflow*G)
      (speed := 1) (K := K) (y := y) (C := C) (Cq := C₀*(1+C)) (L := packetNextParentOrderCost Bflow)
      longPos (by norm_num) (by norm_num) (max_le hR hUR) (by norm_num) le_rfl hK logK hy hC
      le_rfl le_rfl paid price state smooth speed Φ initial regular forward inverse jac
  have scale : Real.log freq = y^(3/4:ℝ) := by
    change Real.log (Real.exp ((outerFastScale z n)^(3/2:ℝ))) = ((outerFastScale z n)^2)^(3/4:ℝ)
    rw [Real.log_exp,← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans (fast n))]
    norm_num
  have stateCost : WeightedSeedStateClass child.flow U (5/4) R
      (packetPhysicalStateCost*(1+y^(3/4:ℝ))) := by
    simpa only [G,scale] using state
  obtain ⟨_,parentClass⟩ := exists_exact_parent_class_on_next_packet_window.choose_spec
  have bounds (R' : ℝ) (hR' : 1 ≤ R') := parentClass
    (T := child.nextPacketStop) (R := R') hy hR packetPhysicalStateCost_pos.le sol
    stateCost smooth regular forward inverse jets shortPos short.le hR'
  have sub : Icc (0:ℝ) child.nextPacketStop ⊆ Icc 0 U := Icc_subset_Icc_right short.le
  have slab := Set.prod_mono sub (Subset.rfl : (univ : Set Space) ⊆ univ)
  exact ⟨pos,advance,lower,upper,past,short,(bounds 1 le_rfl).1,(bounds 1 le_rfl).2.1,initial,
    regular.on_shorter_window short.le,forward.mono slab,inverse.mono slab,
    ⟨K,hK,logK,fun t x => jac ⟨t,sub t.property⟩ x⟩,jets,(fun R' hR' => (bounds R' hR').2.2),
    (paths longPos).restrict_time shortPos short.le⟩

end ChaplyginBlowup.Seed
