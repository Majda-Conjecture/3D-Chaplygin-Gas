import ChaplyginBlowup.ActualNewtonHistoryAtAllPositiveCutoffs
import ChaplyginBlowup.OuterLayerUpdateUniformBounds
import ChaplyginBlowup.OuterSelectedHistorySobolevTails

/-! The physical targets and time windows of the constructed layers. Only
the target on the seed ray is needed to include the first time interval. -/

noncomputable section
open Set Filter Finset
open scoped Topology ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

/-- The first ray fixes the first target. Every comparison starting on the
first positive layer is an update on the preceding member of this family. -/
structure PositiveOuterLayers (μ z : ℝ) (q : ℕ → ℕ) where
  layer : (n : ℕ) → ExactOuterLayer μ z n
  seed : (layer 0).IsManuscriptSeed
  firstTarget : (layer 1).target = (layer 0).nextPacketTarget
  step : ∀ j, ExactOuterLayerUpdate (q (j+1)) outerPacketVelocityGradientCost
    (outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z (j+1)) (layer (j+1)) (layer (j+2))
  secondRadial : SeedSpatialRadialEnvelope (layer 2).nextPacketStop (ENNReal.ofReal (1/8)) (layer 2).flow

theorem FixedOrderFirstNewtonOnSeed.target_from_parent {μ X : ℝ} {p b : ℕ}
    {seed : ExactOuterLayer μ (X^(1/4:ℝ)) 0} {first : ExactOuterLayer μ (X^(1/4:ℝ)) 1} {R : ℝ}
    (physical : FixedOrderFirstNewtonOnSeed p b seed first R) : first.target = seed.nextPacketTarget := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cert⟩ := physical
  exact cert.2.1

/-- Use the original seed and first layer and retain every layer selected by
the Newton history, including the second layer's closed radial envelope. -/
theorem PositivePacketNewtonHistory.exists_positive_outer_layers
    {μ X S K R : ℝ} {radial signed loss E : ℕ → ℝ} {q N : ℕ → ℕ} {p b : ℕ}
    {seed : ExactOuterLayer μ (X^(1/4:ℝ)) 0} {first : ExactOuterLayer μ (X^(1/4:ℝ)) 1}
    (h : PositivePacketNewtonHistory μ (X^(1/4:ℝ)) S K radial signed q N loss E 1)
    (frame : seed.IsManuscriptSeed) (initial : FixedOrderFirstNewtonOnSeed p b seed first R)
    (second : ExactOuterLayerUpdate (q 1) (64*Real.exp 6+3)
      (outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) (X^(1/4:ℝ)) 1) first (h.parent 1 le_rfl).layer)
    (small : radial 2 ≤ 1/8) :
    ∃ stages : PositiveOuterLayers μ (X^(1/4:ℝ)) q,
      stages.layer 0 = seed ∧ stages.layer 1 = first ∧
      ∀ j, stages.layer (j+2) = (h.parent (j+1) (Nat.succ_le_succ (Nat.zero_le j))).layer := by
  let z := X^(1/4:ℝ)
  let layer : (n : ℕ) → ExactOuterLayer μ z n
    | 0 => seed
    | 1 => first
    | j+2 => (h.parent (j+1) (Nat.succ_le_succ (Nat.zero_le j))).layer
  have gradient : 64*Real.exp 6+3 ≤ outerPacketVelocityGradientCost := by
    unfold outerPacketVelocityGradientCost
    linarith only [Real.exp_pos 6]
  have edges (j : ℕ) : Nonempty (ExactOuterLayerUpdate (q (j+1)) outerPacketVelocityGradientCost
      (outerLayerRadialCost (5*(2*(64*Real.exp 6+1)+3)) z (j+1)) (layer (j+1)) (layer (j+2))) := by
    cases j with
    | zero => exact ⟨second.with_uniform_bounds gradient le_rfl⟩
    | succ i =>
      obtain ⟨_,_,step,_⟩ := h.advance (i+1) (Nat.succ_le_succ (Nat.zero_le i))
      exact ⟨step⟩
  exact ⟨⟨layer,frame,initial.target_from_parent,fun j => Classical.choice (edges j),
    (h.parent 1 le_rfl).radial_envelope.mono_budget (ENNReal.ofReal_le_ofReal small)⟩,rfl,rfl,fun _ => rfl⟩

def PositiveOuterLayers.limitTime {μ z : ℝ} {q : ℕ → ℕ} (stages : PositiveOuterLayers μ z q) : ℝ :=
  (∑' n, outerFrameScale z (n+1)/Real.sqrt ((stages.layer n).tilt*(stages.layer n).coupling*outerShearSize z n))/μ

/-- All times, including the first physical delay, come from the measured frames. -/
theorem eventually_positive_outer_layer_clocks {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {q : ℕ → ℕ} (stages : PositiveOuterLayers μ z q),
        let τ n := (stages.layer n).target
        let stop n := τ n+6*outerSlowWidth z n/μ
        let T := stages.limitTime
        2 ≤ z ∧ τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop (𝓝 T) ∧ 0 < T ∧ T ≤ μ⁻¹ ∧
          outerSlowWidth z 0/(2*μ) ≤ T ∧ T < 6*outerSlowWidth z 0/μ ∧
          (∀ n, τ n ∈ Ico 0 T ∧ T-τ n ≤ 4*outerSlowWidth z n/μ ∧ T < stop n) ∧
          ∀ n, stop (n+1) < stop n := by
  filter_upwards [eventually_outer_physical_times_from_frames hD] with μ physical
  intro z q stages τ stop T
  let Δ n := outerFrameScale z (n+1)/Real.sqrt ((stages.layer n).tilt*(stages.layer n).coupling*outerShearSize z n)
  have times (j : ℕ) : τ j = (∑ n ∈ range j, Δ n)/μ := by
    induction j with
    | zero => simpa only [sum_range_zero,zero_div] using stages.seed.target
    | succ j ih =>
      have next : τ (j+1) = τ j+Δ j/μ := by
        cases j with
        | zero => exact stages.firstTarget
        | succ i => exact (stages.step i).nextTarget
      rw [next,ih,sum_range_succ,add_div]
  let measured (t : ℕ → ℝ) : Prop :=
    2 ≤ z ∧ t 0 = 0 ∧ StrictMono t ∧ Tendsto t atTop (𝓝 T) ∧ 0 < T ∧ T ≤ μ⁻¹ ∧
      outerSlowWidth z 0/(2*μ) ≤ T ∧ T < 6*outerSlowWidth z 0/μ ∧
      (∀ n, t n ∈ Ico 0 T ∧ T-t n ≤ 4*outerSlowWidth z n/μ ∧ T < t n+6*outerSlowWidth z n/μ) ∧
      ∀ n, t (n+1)+6*outerSlowWidth z (n+1)/μ < t n+6*outerSlowWidth z n/μ
  exact (congrArg measured (funext times)).mpr (physical (fun n => (stages.layer n).coupling)
    (fun n => (stages.layer n).tilt) (fun n => (stages.layer n).couplingRange) (fun n => (stages.layer n).tiltRange))

/-- The estimates compare genuine increments on one closed old window before
taking its time supremum. Physical increment index j+1 starts on layer j+1. -/
def PositiveOuterLayers.hasPreterminalSobolevTails {μ z : ℝ} {q : ℕ → ℕ}
    (stages : PositiveOuterLayers μ z q) (T : ℝ) : Prop :=
  ∀ S ∈ Ico 0 T, ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ j : ℕ in atTop,
    ∃ inside : ∀ k, S ≤ (stages.layer (j+k+1)).target,
      let price k := oldWindowSobolevCost (inside k) (stages.step (j+k)).velocity (stages.step (j+k)).sound m
      m ≤ q (j+1) ∧ Summable price ∧ (∑' k, price k) ≤ 2*(outerLayerFrequency z (j+1))⁻¹ ∧ (∑' k, price k) < ε

theorem PositiveOuterLayers.preterminal_sobolev_tails {μ z T : ℝ} {q : ℕ → ℕ}
    (stages : PositiveOuterLayers μ z q) (hz : 2 ≤ z) (orders : Monotone q) (unbounded : Tendsto q atTop atTop)
    (mono : Monotone (fun n => (stages.layer n).target)) (times : Tendsto (fun n => (stages.layer n).target) atTop (𝓝 T)) :
    stages.hasPreterminalSobolevTails T := by
  intro S hS m ε hε
  have series := (outerLayerFrequency_inverse_tail hz 1).1
  have freq : Summable (fun n => (outerLayerFrequency z (n+1))⁻¹) := by simpa only [Nat.add_comm 1] using series
  have small := freq.tendsto_atTop_zero.const_mul 2
  rw [mul_zero] at small
  filter_upwards [(times.comp (tendsto_add_atTop_nat 1)).eventually (Ioi_mem_nhds hS.2),
    (unbounded.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop m,small.eventually_lt_const hε]
    with j window order tail
  have inside (k : ℕ) : S ≤ (stages.layer (j+k+1)).target :=
    (le_of_lt window).trans (mono (Nat.add_le_add_right (Nat.le_add_right j k) 1))
  let price k := oldWindowSobolevCost (inside k) (stages.step (j+k)).velocity (stages.step (j+k)).sound m
  have bound (k : ℕ) : price k ≤ (outerLayerFrequency z (j+1+k))⁻¹ := by
    let step := stages.step (j+k)
    have hm : m ≤ q (j+k+1) := order.trans (orders (Nat.add_le_add_right (Nat.le_add_right j k) 1))
    rw [show j+1+k = j+k+1 by omega]
    refine le_trans ?_ step.historyBound
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    let r : Icc (0:ℝ) (stages.layer (j+k+1)).target := ⟨t,t.property.1,t.property.2.trans (inside k)⟩
    change |spatialSobolevTraceSize step.velocity m r + spatialSobolevTraceSize step.sound m r| ≤ _
    have non : 0 ≤ spatialSobolevTraceSize step.velocity m r+spatialSobolevTraceSize step.sound m r :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg non]
    exact (add_le_add (spatialSobolevTraceSize_apply_mono _ r hm) (spatialSobolevTraceSize_apply_mono _ r hm)).trans
      ((Real.le_norm_self _).trans ((spatialSobolevTraceSize step.velocity (q (j+k+1))+
        spatialSobolevTraceSize step.sound (q (j+k+1))).norm_coe_le_norm r))
  have freqTail := (outerLayerFrequency_inverse_tail hz (j+1)).1
  have summable := Summable.of_nonneg_of_le (fun k => norm_nonneg _) bound freqTail
  have total := (summable.tsum_le_tsum bound freqTail).trans (outerLayerFrequency_inverse_tail_le_twice hz (j+1))
  exact ⟨inside,order,summable,total,total.trans_lt tail⟩

end ChaplyginBlowup.Seed
