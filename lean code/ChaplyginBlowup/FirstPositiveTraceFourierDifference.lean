import ChaplyginBlowup.ReferenceInitialFourierFromSeedTail
import ChaplyginBlowup.ReferenceLimitOnPositiveOuterLayers

/-! Initial traces of the first positive layer and the reference of its own history. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Sobolev

/-- The real-order Plancherel bounds on the three velocity coordinates and on
the difference of sound speeds at time zero. -/
def FirstPositiveTraceDifference (s cap : ℝ) (first w : Flow) : Prop :=
  (∀ i : Fin 3, HasNormAtMost s (fun x : Space => w.v 0 x i-first.v 0 x i) cap) ∧
    HasNormAtMost s (fun x : Space => (w.ρ 0 x)⁻¹-(first.ρ 0 x)⁻¹) cap

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem eventually_first_positive_trace_difference {D s : ℝ} (hD : 0 < D)
    (m : ℕ) (hsm : s ≤ (m:ℝ)) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {q : ℕ → ℕ} {stages : PositiveOuterLayers μ z q} {w : Flow},
        ReferenceOnPositiveOuterLayers stages w → Monotone q → Tendsto q atTop atTop →
        m ≤ q 1 → FirstPositiveTraceDifference s (μ^2/4) (stages.layer 1).flow w := by
  let cost := 8*(2:ℝ)^m
  have hCost : 0 < cost := by dsimp only [cost]; positivity
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) hD)
  filter_upwards [eventually_positive_outer_layer_clocks hD,self_mem_nhdsWithin,
    grow.eventually (eventually_outerLayerFrequency_initial_budget D (inv_pos.mpr hCost))]
    with μ clocks positive total
  intro z q stages w ref orders unbounded order
  have hμ : 0 < μ := positive
  have power : (μ^(-1/D))^(-D) = μ := by
    rw [← Real.rpow_mul hμ.le,show -1/D*(-D) = 1 by field_simp [hD.ne'],Real.rpow_one]
  rw [power] at total
  let z₁ := outerFastScale z 1
  have freq (n : ℕ) : outerLayerFrequency z₁ n = outerLayerFrequency z (n+1) :=
    congrArg (fun a : ℝ => Real.exp (a^(3/2:ℝ))) (outerFastScale_from_layer z 1 n)
  have term := total.1.le_tsum 1 (fun _ _ => inv_nonneg.mpr (Real.exp_pos _).le)
  have paid : cost*(outerLayerFrequency z 1)⁻¹ ≤ μ^2 := by
    have h := mul_le_mul_of_nonneg_left (term.trans total.2.le) hCost.le
    simpa only [← mul_assoc,mul_inv_cancel₀ hCost.ne',one_mul] using h
  have cap : (2:ℝ)^m*(2*(outerLayerFrequency z₁ 0)⁻¹) ≤ μ^2/4 := by
    rw [freq]
    dsimp only [cost] at paid
    linarith only [paid]
  let L := stages.layer
  let u n := (L (n+1)).flow
  let τ n := (L (n+1)).target
  let stop n := τ n+6*outerSlowWidth z (n+1)/μ
  let T := stages.limitTime
  obtain ⟨hz,_,mono,times,hT,_,_,_,windows,_⟩ := clocks stages
  have hZ := hz.trans (initial_scale_le_outerFastScale (one_le_two.trans hz) 1)
  have hq : Monotone (fun n => q (n+1)) := fun _ _ h => orders (Nat.add_le_add_right h 1)
  have hτ : Monotone τ := fun _ _ h => mono.monotone (Nat.add_le_add_right h 1)
  have hτ₀ (n : ℕ) : 0 ≤ τ n := (windows (n+1)).1.1
  have cover (t : ℝ) (ht : t ∈ Ico 0 T) : ∃ j, t < τ j :=
    ((times.comp (tendsto_add_atTop_nat 1)).eventually (Ioi_mem_nhds ht.2)).exists
  have live n : SolvesOn (u n) (stop n) := (L (n+1)).solves
  let V n := (stages.step n).velocity
  let C n := (stages.step n).sound
  have stepSize (n : ℕ) : ‖spatialSobolevTraceSize (V n) (q (n+1))+
      spatialSobolevTraceSize (C n) (q (n+1))‖ ≤ (outerLayerFrequency z₁ n)⁻¹ := by
    rw [freq]; exact (stages.step n).historyBound
  have phys (x : Space) := ref.physical_limit 0 ⟨le_rfl,hT⟩ x
  have jets := (outer_initial_sobolev_of_physical_limit hZ u stop τ hτ live
    (fun j n _ => (windows (j+1)).1.2.trans (windows (n+1)).2.2) cover
    (fun n => q (n+1)) hq (unbounded.comp (tendsto_add_atTop_nat 1)) V C
    (fun n => (stages.step n).velocitySpatial) (fun n => (stages.step n).soundSpatial)
    (fun n => (stages.step n).velocityRep) (fun n => (stages.step n).soundRep) stepSize
    hT hτ₀ (fun n => (L (n+1)).initialRegularity) w ref.solves ref.endpoint
    (fun x => ⟨(phys x).1.comp (tendsto_add_atTop_nat 1),(phys x).2.comp (tendsto_add_atTop_nat 1)⟩)).2
  let c (v : Flow) (x : Space) := (v.ρ 0 x)⁻¹-1
  have smooth (v : Flow) {S : ℝ} (sol : SolvesOn v S) :
      ContDiff ℝ ∞ v.trace.v ∧ ContDiff ℝ ∞ (c v) := by
    have jet : ContDiff ℝ ∞ (fun x : Space => flowSoundField v (0,x)) :=
      (flowSoundField_contDiffOn sol).comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun _ => ⟨⟨le_rfl,sol.positiveTime⟩,trivial⟩)
    exact ⟨(WithLp.sndL 2 ℝ ℝ Space).contDiff.comp jet,(WithLp.fstL 2 ℝ ℝ Space).contDiff.comp jet⟩
  constructor
  · intro i
    have proj : ‖(EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      exact PiLp.norm_apply_le x i
    apply HasNormAtMost.mono_budget _ cap
    exact hasNormAtMost_initial_difference_of_old_windows hZ m hsm τ hτ₀ (fun n => q (n+1)) hq order
      (fun n => (u n).trace.v) (fun n => (smooth (u n) (live n)).1) V
      (fun n => (stages.step n).velocitySpatial _) (fun n => (stages.step n).velocityRep _)
      (fun n => (norm_le_norm_add_of_nonneg_traces _ _ (fun _ => Real.sqrt_nonneg _)
        (fun _ => Real.sqrt_nonneg _)).trans (stepSize n))
      w.trace.v (smooth w ref.solves).1 (fun l x => (jets l x).1) (EuclideanSpace.proj i) proj
  · have read (n : ℕ) : (C n [] (leftEndpoint (hτ₀ n)) : Space → ℝ) =ᵐ[volume]
        fun x => c (u (n+1)) x-c (u n) x := by
      refine ((stages.step n).soundRep (leftEndpoint (hτ₀ n))).trans (.of_forall fun x => ?_)
      change ((u (n+1)).ρ 0 x)⁻¹-((u n).ρ 0 x)⁻¹ =
        (((u (n+1)).ρ 0 x)⁻¹-1)-(((u n).ρ 0 x)⁻¹-1)
      abel
    have soundSize (n : ℕ) : ‖spatialSobolevTraceSize (C n) (q (n+1))‖ ≤ (outerLayerFrequency z₁ n)⁻¹ := by
      have h := norm_le_norm_add_of_nonneg_traces (spatialSobolevTraceSize (C n) (q (n+1)))
        (spatialSobolevTraceSize (V n) (q (n+1))) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      rw [add_comm (spatialSobolevTraceSize (C n) (q (n+1))) (spatialSobolevTraceSize (V n) (q (n+1)))] at h
      exact h.trans (stepSize n)
    have d := hasNormAtMost_initial_difference_of_old_windows hZ m hsm τ hτ₀ (fun n => q (n+1)) hq order
      (fun n => c (u n)) (fun n => (smooth (u n) (live n)).2) C
      (fun n => (stages.step n).soundSpatial _) read soundSize (c w) (smooth w ref.solves).2
      (fun l x => (jets l x).2) (ContinuousLinearMap.id ℝ ℝ) (by simp)
    have same : (ContinuousLinearMap.id ℝ ℝ) ∘ (c w - c (u 0)) =
        fun x => (w.ρ 0 x)⁻¹-((stages.layer 1).flow.ρ 0 x)⁻¹ := by
      funext x
      change ((w.ρ 0 x)⁻¹-1)-(((u 0).ρ 0 x)⁻¹-1) =
        (w.ρ 0 x)⁻¹-((u 0).ρ 0 x)⁻¹
      abel
    rw [same] at d
    exact d.mono_budget cap

end ChaplyginBlowup.Seed
