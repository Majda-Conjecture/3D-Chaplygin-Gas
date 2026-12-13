import ChaplyginBlowup.AcousticJacobiBesselTraceJets
import ChaplyginBlowup.TimeGraphMapTrace

/-! Identify the spatial-jet construction of the Bessel source with
the trace of the actual two-source time graph, including the endpoints. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz
open Sobolev (besselGradientL2)

local notation "CSpatialL2" => Sobolev.SpatialL2

set_option maxHeartbeats 9400000 in
theorem jacobiBesselValue_trace_eq_of_graph
    {T a R : ℝ} (hT : 0 < T) {v : SpaceTime → Space} (i : Fin 3)
    (U : Bool × Fin 3 → Trace T CSpatialL2)
    (X : Bool × Fin 3 → H1 (E := CSpatialL2) T)
    (hX : ∀ j, (X j : Graph T CSpatialL2).fst =
      (besselGradientL2 j.2).compLpL 2 (timeMeasure T) (traceToLp hT.le (U j)))
    (Y : H1 (E := ScalarL2) T) (V : Trace T ScalarL2)
    (hY : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (Y : Graph T ScalarL2).fst t x =
        ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
          (((X j : Graph T CSpatialL2).fst t) x).re)
    (hV : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space),
      V t x = ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
        ((besselGradientL2 j.2 (U j t)) x).re) :
    V = trace hT Y := by
  have hTrace (j : Bool × Fin 3) (t : Icc (0:ℝ) T) :
      trace hT (X j) t = besselGradientL2 j.2 (U j t) := by
    have h := trace_eq_map_of_graphValue hT (besselGradientL2 j.2) (U j) (X j) (hX j)
    exact congrArg (fun w : Trace T CSpatialL2 => w t) h
  apply traceToLp_injective_of_pos hT
  rw [trace_toLp hT Y]
  apply Lp.ext
  filter_upwards [traceToLp_ae hT.le V,hY,
    ae_all_iff.mpr (fun j : Bool × Fin 3 => trace_ae_eq hT (X j)),
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t hVT hYT hXat ht
  let p : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self ht⟩
  have hXval (j : Bool × Fin 3) :
      (X j : Graph T CSpatialL2).fst t = besselGradientL2 j.2 (U j p) := by
    have h := hXat j
    rw [traceExtension,projIcc_of_mem _ p.property] at h
    exact h.trans (hTrace j p)
  change traceToLp hT.le V t = (Y : Graph T ScalarL2).fst t
  rw [hVT,traceExtension,projIcc_of_mem _ p.property]
  apply Lp.ext
  filter_upwards [hV p,hYT] with x hVx hYx
  rw [hVx,hYx]
  exact Finset.sum_congr rfl (fun j _ => by rw [hXval j])

end ChaplyginBlowup.Acoustic
