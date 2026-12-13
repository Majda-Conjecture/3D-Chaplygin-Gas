import ChaplyginBlowup.ReferenceLimitOnPositiveOuterLayers
import ChaplyginBlowup.OuterFiniteOldWindowMachPeak

/-! Pointwise convergence of the curls of the original physical layers,
and their uniform change on every positive parent's full old window. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
theorem ReferenceOnPositiveOuterLayers.tendsto_curl {μ z : ℝ} {q : ℕ → ℕ}
    {stages : PositiveOuterLayers μ z q} {w : Flow} (ref : ReferenceOnPositiveOuterLayers stages w)
    (hz : 2 ≤ z) (orders : Monotone q) (unbounded : Tendsto q atTop atTop)
    (inside : ∀ n, stages.limitTime < (stages.layer n).target+6*outerSlowWidth z n/μ)
    {t : ℝ} (ht : t ∈ Ico 0 stages.limitTime) (x : Space) :
    Tendsto (fun n => curl ((stages.layer n).flow.v t) x) atTop (𝓝 (curl (w.v t) x)) := by
  let T := stages.limitTime
  let u n := (stages.layer (n+1)).flow
  let τ n := (stages.layer (n+1)).target
  let stop n := τ n+6*outerSlowWidth z (n+1)/μ
  let v := outerFastScale z 1
  have hv : 2 ≤ v := hz.trans (initial_scale_le_outerFastScale (one_le_two.trans hz) 1)
  have freq n : outerLayerFrequency v n = outerLayerFrequency z (n+1) :=
    congrArg (fun a : ℝ => Real.exp (a^(3/2:ℝ))) (outerFastScale_from_layer z 1 n)
  have time : Tendsto τ atTop (𝓝 T) := ref.time_limit.comp (tendsto_add_atTop_nat 1)
  have cover (a : ℝ) (ha : a ∈ Ico 0 T) : ∃ j, a < τ j := (time.eventually (Ioi_mem_nhds ha.2)).exists
  have ord : Tendsto (fun n => q (n+1)) atTop atTop := unbounded.comp (tendsto_add_atTop_nat 1)
  have bound n : ‖spatialSobolevTraceSize (stages.step n).velocity (q (n+1))+
      spatialSobolevTraceSize (stages.step n).sound (q (n+1))‖ ≤ (outerLayerFrequency v n)⁻¹ := by
    rw [freq]; exact (stages.step n).historyBound
  obtain ⟨Z,M,_,_,deriv,jets,tail⟩ := exists_outer_reference_sound_limit hv u stop τ
    (fun _ _ le => ref.increasing.monotone (Nat.add_le_add_right le 1)) (fun n => (stages.layer (n+1)).solves)
    (fun j n _ => (ref.increasing.monotone.ge_of_tendsto ref.time_limit (j+1)).trans_lt (inside (n+1)))
    cover (fun n => q (n+1)) (fun _ _ le => orders (Nat.add_le_add_right le 1)) ord
    (fun n => (stages.step n).velocity) (fun n => (stages.step n).sound)
    (fun n => (stages.step n).velocitySpatial) (fun n => (stages.step n).soundSpatial)
    (fun n => (stages.step n).velocityRep) (fun n => (stages.step n).soundRep) bound
  obtain ⟨j,window⟩ := cover t ht
  have same : w.v t = (outerReferenceFlow (Z [])).v t := by
    funext y
    have full := ((ref.physical_limit t ht y).1).comp (tendsto_add_atTop_nat 1)
    have jet := (jets [] j).tendsto_at (x := (t,y)) ⟨⟨ht.1,window.le⟩,mem_univ _⟩
    exact tendsto_nhds_unique full (((WithLp.sndL 2 ℝ ℝ Space).continuous.tendsto _).comp jet)
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have freqZero : Tendsto (fun n => (outerLayerFrequency v n)⁻¹) atTop (𝓝 0) := by
    simpa only [Nat.zero_add] using (outerLayerFrequency_inverse_tail hv 0).1.tendsto_atTop_zero
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun n => 12*(M*(2*(outerLayerFrequency v n)⁻¹))) ?_
    (by simpa only [mul_zero] using ((freqZero.const_mul 2).const_mul M).const_mul 12)
  filter_upwards [ord.eventually_ge_atTop 3,time.eventually (Ioi_mem_nhds ht.2)] with n enough live
  rw [norm_sub_rev,same]
  exact outerReferenceFlow_curl_error ht Z ((u n).v t) (deriv [] _ ⟨ht,mem_univ x⟩)
    (fun i => tail [i] n enough (t,x) ⟨⟨ht.1,(le_of_lt live)⟩,mem_univ x⟩)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
/-- From the first positive stage onward the limit changes the vorticity by
at most μ² on each old time window, simultaneously for every point. -/
theorem eventually_positive_outer_layers_retain_old_curls {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {q : ℕ → ℕ} {stages : PositiveOuterLayers μ z q} {w : Flow},
      ReferenceOnPositiveOuterLayers stages w → Monotone q → Tendsto q atTop atTop → 3 ≤ q 1 →
      ∀ n t, t ∈ Icc 0 (stages.layer (n+1)).target → ∀ x,
        ‖curl (w.v t) x-curl ((stages.layer (n+1)).flow.v t) x‖ ≤ μ^2 := by
  filter_upwards [eventually_finite_old_window_retains_curl_peaks hD,eventually_positive_outer_layer_clocks hD]
    with μ finite clocks
  intro z q stages w ref orders unbounded three n t ht x
  obtain ⟨hz,_,inc,_,_,_,_,_,windows,_⟩ := clocks stages
  let τ j := (stages.layer (j+1)).target
  let u j := (stages.layer (j+1)).flow
  have window : t ∈ Ico 0 stages.limitTime := ⟨ht.1,ht.2.trans_lt (windows (n+1)).1.2⟩
  have conv := ref.tendsto_curl hz orders unbounded (fun j => (windows j).2.2) window x
  have shifted : Tendsto (fun k => curl ((u (n+k)).v t) x) atTop (𝓝 (curl (w.v t) x)) := by
    apply (conv.comp (tendsto_add_atTop_nat (n+1))).congr
    intro k
    change curl ((stages.layer (k+(n+1))).flow.v t) x = curl ((stages.layer (n+k+1)).flow.v t) x
    rw [show k+(n+1) = n+k+1 by omega]
  apply le_of_tendsto ((shifted.sub_const (curl ((u n).v t) x)).norm)
  apply Eventually.of_forall
  intro k
  let layer (i : Fin (k+1)) := u (n+i)
  let target (i : Fin k) := τ (n+i)
  have old (i : Fin k) : τ n ≤ target i := inc.monotone (Nat.add_le_add_right (Nat.le_add_right n i) 1)
  have enough (i : Fin k) : 3 ≤ q (n+i+1) := three.trans (orders (Nat.le_add_left 1 (n+i)))
  have smooth (i : Fin (k+1)) (a : ℝ) (ha : a ∈ Icc 0 (τ n)) : ContDiff ℝ ∞ ((layer i).v a) :=
    (stages.layer (n+i+1)).solves.smoothV.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun y => ⟨⟨ha.1,(ha.2.trans_lt (windows (n+1)).1.2).trans (windows (n+i+1)).2.2⟩,mem_univ y⟩)
  have paid (i : Fin k) :
      ‖spatialSobolevTraceSize (stages.step (n+i)).velocity (q (n+i+1))+
        spatialSobolevTraceSize (stages.step (n+i)).sound (q (n+i+1))‖ ≤ (outerLayerFrequency z (n+1+i))⁻¹ := by
    rw [Nat.add_right_comm n 1]; exact (stages.step (n+i)).historyBound
  have keep := (finite (n+1) k layer target old (fun i => q (n+i+1)) enough
    (fun i => (stages.step (n+i)).velocity) (fun i => (stages.step (n+i)).sound)
    (fun i => (stages.step (n+i)).velocitySpatial) (fun i => (stages.step (n+i)).velocityRep)
    paid smooth).1 t ht x
  simpa only [layer,Fin.val_last,Fin.val_zero,Nat.add_zero] using keep

end ChaplyginBlowup.Seed
