import ChaplyginBlowup.OuterPhysicalLifespan
import ChaplyginBlowup.OuterExactLayerHistory
import ChaplyginBlowup.OuterMachRadialCosts
import ChaplyginBlowup.PhysicalStageStateCurves
import ChaplyginBlowup.OuterRadialTrace
import ChaplyginBlowup.LockedTheorem11Conclusions
import ChaplyginBlowup.Vorticity

/-! The velocity at time zero and at the singular time is obtained by evaluating the
same absolutely convergent series of physical layer increments (supplement, §6). -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty

namespace ChaplyginBlowup.Acoustic

private theorem velocity_increment_limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (v : ℕ → E) (hNorm : Summable (fun n => ‖v (n+1) - v n‖)) :
    ∃ z : E, Tendsto v atTop (𝓝 z) ∧ HasSum (fun n => v (n+1) - v n) (z - v 0) := by
  have hSum : Summable (fun n => v (n+1) - v n) := hNorm.of_norm
  let z := v 0 + ∑' n, (v (n+1) - v n)
  refine ⟨z, ?_, ?_⟩
  · have limit := (tendsto_const_nhds (x := v 0)).add hSum.hasSum.tendsto_sum_nat
    apply limit.congr' (Eventually.of_forall ?_)
    intro n
    change v 0 + (∑ k ∈ Finset.range n, (v (k+1) - v k)) = v n
    rw [Finset.sum_range_sub v n]
    abel
  · simpa only [z, add_sub_cancel_left] using hSum.hasSum

private theorem physical_layer_velocity_curve {μ z T : ℝ} {n : ℕ}
    (layer : ExactOuterLayer μ z n)
    (inside : T < layer.target + 6 * outerSlowWidth z n / μ) :
    ∃ V : C(Icc (0 : ℝ) T, C₀(Space, Space)),
      ∀ t x, V t x = layer.flow.v t x := by
  obtain ⟨a, R, M, ha, hR, weighted⟩ := layer.weighted
  obtain ⟨V, _, represents, _⟩ := exists_state_curves_of_weighted_stage layer.solves inside
    ha hR (M := M) (fun t ht => weighted t ⟨ht.1, ht.2.trans_lt inside⟩)
  exact ⟨V, represents⟩

private theorem physical_velocity_increment_paid {μ z T K cost : ℝ} {n q : ℕ}
    {parent : ExactOuterLayer μ z n} {child : ExactOuterLayer μ z (n+1)}
    (step : ExactOuterLayerUpdate q K cost parent child)
    (parentWindow : T < parent.target + 6 * outerSlowWidth z n / μ)
    (childWindow : T < child.target + 6 * outerSlowWidth z (n+1) / μ)
    (V W : C(Icc (0 : ℝ) T, C₀(Space, Space)))
    (parentRep : ∀ t x, V t x = parent.flow.v t x)
    (childRep : ∀ t x, W t x = child.flow.v t x) : ‖W - V‖ ≤ cost := by
  apply le_trans ?_ step.radialBudget
  apply (ContinuousMap.norm_le _ (integral_nonneg step.nonnegative)).2
  intro t
  have ht₀ := t.property.1
  have ht₁ := t.property.2.trans_lt parentWindow
  have ht₂ := t.property.2.trans_lt childWindow
  change ‖W t - V t‖ ≤ _
  apply c0_norm_le_radialEnvelope _ ?_ step.integrable step.nonnegative ?_
  · change ContDiff ℝ 1 (fun x => W t x - V t x)
    simp only [childRep, parentRep]
    exact ((child.solves.smoothV_slice ⟨ht₀, ht₂⟩).sub
      (parent.solves.smoothV_slice ⟨ht₀, ht₁⟩)).of_le (by simp)
  · intro x
    change ‖fderiv ℝ (fun y => W t y - V t y) x‖ ≤ _
    simp only [childRep, parentRep]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (step.radialGradient t ⟨ht₀, ht₂⟩ x)

set_option maxHeartbeats 1800000 in
private theorem velocity_series_identified_on_closed_path {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T)
    (V : ℕ → C(Icc (0 : ℝ) T, C₀(Space, E)))
    (e : C(Icc (0 : ℝ) T, C₀(Space, E)))
    (absSum : Summable (fun n => ‖V (n+1) - V n‖))
    (left : ∀ (t : Icc (0 : ℝ) T), (t : ℝ) < T → ∀ x,
      Tendsto (fun n => V n t x) atTop (𝓝 (e t x))) :
    HasSum (fun n => V (n+1) - V n) (e - V 0) ∧
      ∀ t : Icc (0 : ℝ) T, e t = V 0 t + ∑' n, (V (n+1) t - V n t) := by
  obtain ⟨total, converges, totalSum⟩ := velocity_increment_limit (E := C(Icc (0 : ℝ) T, C₀(Space, E))) V absSum
  have agrees : EqOn (fun t => total t) (fun t => e t) {t | (t : ℝ) < T} := by
    intro t before
    apply ZeroAtInftyContinuousMap.ext
    intro x
    have evaluation : Continuous (fun f : C(Icc (0 : ℝ) T, C₀(Space, E)) => f t x) :=
      (EndpointState.continuous_evaluation x).comp (continuous_eval_const t)
    exact tendsto_nhds_unique ((evaluation.tendsto total).comp converges) (left t before x)
  have eqTotal : total = e := ContinuousMap.ext fun t =>
    agrees.closure total.continuous e.continuous (EndpointState.dense_before_end hT t)
  have series : HasSum (fun n => V (n+1) - V n) (e - V 0) := by
    rw [← eqTotal]
    exact totalSum
  refine ⟨series, ?_⟩
  intro t
  have evaluated : HasSum (fun n => V (n+1) t - V n t) (e t - V 0 t) :=
    ContinuousMap.hasSum_apply series t
  rw [evaluated.tsum_eq]
  abel

set_option maxHeartbeats 1000000 in
/-- For the history of the reference solution, the actual frame clocks give a common
closed interval. Its radial budget controls the sum of uniform velocity norms there.
The series evaluates to the reference velocity in the space of functions vanishing
at infinity, including at the singular time. -/
theorem eventually_reference_velocity_series_on_exact_history {D Krad : ℝ}
    (hD : 0 < D) (hRad : 0 < Krad) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4 : ℝ)
      ∀ (L : (n : ℕ) → ExactOuterLayer μ z n) (q : ℕ → ℕ) (Kshear T : ℝ) (w : Flow),
        (L 0).target = 0 →
        (∀ n, Nonempty (ExactOuterLayerUpdate (q n) Kshear
          (outerLayerRadialCost Krad z n) (L n) (L (n+1)))) →
        Tendsto (fun n => (L n).target) atTop (𝓝 T) →
        (∀ t ∈ Ico 0 T, ∀ x, Tendsto (fun n => (L n).flow.v t x) atTop (𝓝 (w.v t x))) →
        ∀ e : EndpointPair T, e.restrictsTo w →
          ∃ V : ℕ → C(Icc (0 : ℝ) T, C₀(Space, Space)),
            (∀ n t x, V n t x = (L n).flow.v t x) ∧
            Summable (fun n => ‖V (n+1) - V n‖) ∧
            (∑' n, ‖V (n+1) - V n‖) ≤ μ^2 ∧
            HasSum (fun n => V (n+1) - V n) (e.1 - V 0) ∧
            ∀ t : Icc (0 : ℝ) T,
              e.1 t = V 0 t + ∑' n, (V (n+1) t - V n t) := by
  filter_upwards [eventually_outer_physical_times_from_frames hD,
    eventually_outerLayerRadialCost_mach_budget hD hRad zero_lt_one] with μ clock radial
  intro z L q Kshear T w seedAtZero updates targets reference e extension
  let step (n : ℕ) := Classical.choice (updates n)
  let delay (n : ℕ) := outerFrameScale z (n+1) /
    Real.sqrt ((L n).tilt * (L n).coupling * outerShearSize z n)
  have targetClock (j : ℕ) : (L j).target = (∑ n ∈ Finset.range j, delay n) / μ := by
    induction j with
    | zero => simpa only [Finset.sum_range_zero, zero_div] using seedAtZero
    | succ j ih => rw [(step j).nextTarget, ih, Finset.sum_range_succ, add_div]
  obtain ⟨_, _, _, clockLimit, clockPositive, _, _, _, windows, _⟩ :=
    clock (fun n => (L n).coupling) (fun n => (L n).tilt)
      (fun n => (L n).couplingRange) (fun n => (L n).tiltRange)
  have sameTime : T = (∑' n, delay n) / μ := tendsto_nhds_unique targets
    (clockLimit.congr' (Eventually.of_forall fun n => (targetClock n).symm))
  have inside (n : ℕ) : T < (L n).target + 6 * outerSlowWidth z n / μ := by
    rw [sameTime, targetClock n]
    exact (windows n).2.2
  have paths (n : ℕ) := physical_layer_velocity_curve (L n) (inside n)
  choose V represents using paths
  have paid (n : ℕ) : ‖V (n+1) - V n‖ ≤ outerLayerRadialCost Krad z n :=
    physical_velocity_increment_paid (step n) (inside n) (inside (n+1)) (V n) (V (n+1))
      (represents n) (represents (n+1))
  have absSum : Summable (fun n => ‖V (n+1) - V n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg (V (n+1) - V n)) paid radial.1
  have budget : (∑' n, ‖V (n+1) - V n‖) ≤ μ^2 :=
    (absSum.tsum_le_tsum paid radial.1).trans (by simpa only [one_mul] using radial.2.le)
  have hT : 0 < T := by rw [sameTime]; exact clockPositive
  have left (t : Icc (0 : ℝ) T) (before : (t : ℝ) < T) (x : Space) :
      Tendsto (fun n => V n t x) atTop (𝓝 (e.1 t x)) := by
    rw [(extension t before x).1]
    exact (reference t ⟨t.property.1, before⟩ x).congr'
      (Eventually.of_forall fun n => (represents n t x).symm)
  obtain ⟨series, evaluated⟩ := velocity_series_identified_on_closed_path (E := Space) (T := T) hT V e.1 absSum left
  exact ⟨V, represents, absSum, budget, series, evaluated⟩

end ChaplyginBlowup.Acoustic
