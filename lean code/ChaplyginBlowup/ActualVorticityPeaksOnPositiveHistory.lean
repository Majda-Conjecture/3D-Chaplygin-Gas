import ChaplyginBlowup.ActualPositiveReferenceAtFixedMach
import ChaplyginBlowup.FirstPeakOnTheSecondPhysicalRay
import ChaplyginBlowup.PositiveOuterLayerVorticity

/-! Every positive target retains its original physical shear in the
reference solution, starting with the first packet on the seed ray. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

def PositiveOuterLayers.retainsEveryPacket {μ z : ℝ} {q : ℕ → ℕ}
    (stages : PositiveOuterLayers μ z q) (w : Flow) : Prop :=
  (∀ n t, t ∈ Icc 0 (stages.layer (n+1)).target → ∀ x,
    ‖curl (w.v t) x-curl ((stages.layer (n+1)).flow.v t) x‖ ≤ μ^2) ∧
  ∀ n, μ*outerShearSize z (n+1)/4 ≤ ‖curl (w.v (stages.layer (n+1)).target) 0‖

private theorem positive_child_curl {μ z : ℝ} {q : ℕ → ℕ} (stages : PositiveOuterLayers μ z q)
    (hμ : 0 < μ) (hz : 2 ≤ z) (large : max 20 (16*outerPacketVelocityGradientCost) ≤ Real.exp z)
    (n : ℕ) :
    μ*outerShearSize z (n+2)/2 ≤ ‖curl ((stages.layer (n+2)).flow.v (stages.layer (n+2)).target) 0‖ := by
  let child := stages.layer (n+2)
  let v := outerFastScale z n
  have hv : 2 ≤ v := hz.trans (initial_scale_le_outerFastScale (one_le_two.trans hz) n)
  have expBound j : max 20 (16*outerPacketVelocityGradientCost) ≤ Real.exp (outerFastScale z j) :=
    large.trans (Real.exp_le_exp.mpr (initial_scale_le_outerFastScale (one_le_two.trans hz) j))
  have ratio : 16*outerPacketVelocityGradientCost*outerShearSize z (n+1) ≤ outerShearSize z (n+2) := calc
    _ ≤ Real.exp v*Real.exp v := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (expBound n)) (Real.exp_pos v).le
    _ ≤ Real.exp (v^2) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (zero_le_two.trans hv)]
  have height : 20 ≤ outerShearSize z (n+2) := (le_max_left _ _).trans (expBound (n+1))
  obtain ⟨E,parent,err,split⟩ := (stages.step n).peak
  have parentPaid : 16*‖child.parentGradient‖ ≤ outerShearSize z (n+2) :=
    (mul_le_mul_of_nonneg_left parent (by norm_num : (0:ℝ) ≤ 16)).trans (by simpa only [mul_assoc] using ratio)
  have f : 1 ≤ outerLayerFrequency z (n+1) :=
    Real.one_le_exp_iff.mpr (Real.rpow_nonneg (sq_nonneg (outerFastScale z n)) _)
  have small := err.trans (Real.rpow_le_one_of_one_le_of_nonpos f (by norm_num))
  have left : outerShearSize z (n+2)/2 ≤ outerShearSize z (n+2)-4*‖child.parentGradient‖-4*‖E‖ := by
    linarith only [parentPaid,height,small]
  have curlSize := outer_curl_lowerBound_of_rankOne hμ.le (by linarith only [height] : 0 ≤ outerShearSize z (n+2))
    child.normal child.amplitudeDirection child.normalUnit child.amplitudeUnit child.perpendicular child.parentGradient E split
  linarith only [mul_le_mul_of_nonneg_left left hμ.le,curlSize]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 9000000 in
theorem eventually_reference_retains_every_positive_packet {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {q : ℕ → ℕ} {stages : PositiveOuterLayers μ z q} {w : Flow},
        ReferenceOnPositiveOuterLayers stages w → Monotone q → Tendsto q atTop atTop → 3 ≤ q 1 →
        ∀ {N : ℕ} {R cost : ℝ} {trial : SpaceTime → SoundState} {words : Option (ℕ × ℝ)},
          SecondNewtonFiniteTrialOnFirstParent (stages.layer 1) N R cost trial words → stages.retainsEveryPacket w := by
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD))
  have near : Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [eventually_positive_outer_layers_retain_old_curls hD,eventually_positive_outer_layer_clocks hD,
    (Real.tendsto_exp_atTop.comp fast).eventually_ge_atTop (max 20 (16*outerPacketVelocityGradientCost)),
    near.eventually_le_const zero_lt_one,self_mem_nhdsWithin] with μ keeps clocks large hμ₁ hμ
  intro z q stages w ref orders unbounded three N R cost trial words packet
  have pos : 0 < μ := hμ
  obtain ⟨hz,_,_,_,_,_,_,_,windows,_⟩ := clocks stages
  have old := keeps ref orders unbounded three
  refine ⟨old,?_⟩
  intro n
  let child := stages.layer (n+1)
  let A := outerShearSize z (n+1)
  have height : 20 ≤ A := ((le_max_left _ _).trans large).trans
    (Real.exp_le_exp.mpr (initial_scale_le_outerFastScale (one_le_two.trans hz) n))
  have half : μ*A/2 ≤ ‖curl (child.flow.v child.target) 0‖ := by
    cases n with
    | zero => exact packet.first_curl_at_activation pos
    | succ j => exact positive_child_curl stages pos hz large j
  have loss := old n child.target ⟨(windows (n+1)).1.1,le_rfl⟩ 0
  have diff := norm_sub_norm_le (curl (child.flow.v child.target) 0) (curl (w.v child.target) 0)
  rw [norm_sub_rev] at diff
  have allowance : μ ≤ A/4 := by linarith only [height,hμ₁]
  change ‖curl (w.v child.target) 0-curl (child.flow.v child.target) 0‖ ≤ μ^2 at loss
  change μ*A/4 ≤ ‖curl (w.v child.target) 0‖
  linarith only [half,loss,diff,mul_le_mul_of_nonneg_left allowance pos.le]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- The seed, every target peak, the old-window estimates, the preterminal
Euler solution and its unique closed endpoint are selected at one fixed Mach. -/
theorem exists_actual_reference_retaining_every_packet {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) :
    ∃ D A : ℝ, 0 < D ∧ 0 < A ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/D)
      let z := X^(1/4:ℝ)
      let S := 6*X^(-(498:ℝ))
      ∃ (q : ℕ → ℕ) (stages : PositiveOuterLayers μ z q) (w : Flow) (ep : EndpointPair stages.limitTime),
        0 < μ ∧ Monotone q ∧ Tendsto q atTop atTop ∧
        ExactSeedInitialFourierBudget s (A*μ^(1/(1+η):ℝ)) (stages.layer 0).flow ∧
        SeedMachStateBound (S/μ) μ A (stages.layer 0).flow ∧
        (∃ R, FixedOrderFirstNewtonOnSeed (max 23 (⌈s+8⌉₊+1)) 5 (stages.layer 0) (stages.layer 1) R) ∧
        ReferenceOnPositiveOuterLayers stages w ∧ stages.retainsEveryPacket w ∧ ep.restrictsTo w ∧
        (∀ t : Icc (0:ℝ) stages.limitTime, ‖ep.1 t‖ ≤ 1) ∧
        (∀ (t : Icc (0:ℝ) stages.limitTime) x, 1/2 ≤ 1+ep.2 t x ∧ 1+ep.2 t x ≤ 3/2) ∧
        ∀ other : EndpointPair stages.limitTime, other.restrictsTo w → other = ep := by
  let q₀ := max 23 (⌈s+8⌉₊+1)
  obtain ⟨D,A,_,hD,hA,L,_,_,_,_,_,_,large,_,built⟩ := exists_actual_positive_reference_at_fixed_mach hs hη
  refine ⟨D,A,hD,hA,?_⟩
  filter_upwards [built,eventually_reference_retains_every_positive_packet hD,
    eventually_outerManuscriptDerivativeOrder hD q₀ L large] with μ selected keep eligible
  intro X z S
  obtain ⟨hμ,stages,_,w,ep,_,fourier,state,⟨Rfirst,_,initial,_⟩,⟨_,_,_,literal⟩,
    ref,agrees,speed,range,unique⟩ := selected
  have three : 3 ≤ outerManuscriptDerivativeOrder z q₀ L 1 :=
    ((by decide : 3 ≤ 23).trans (le_max_left _ _)).trans (eligible.2.2 1).1
  exact ⟨_,stages,w,ep,hμ,eligible.1,eligible.2.1,fourier,state,⟨Rfirst,initial⟩,ref,
    keep ref eligible.1 eligible.2.1 three literal,agrees,speed,range,unique⟩

end ChaplyginBlowup.Seed
