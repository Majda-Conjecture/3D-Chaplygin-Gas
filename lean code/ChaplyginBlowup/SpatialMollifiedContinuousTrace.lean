import ChaplyginBlowup.ProjectedSpatialMollifier
import ChaplyginBlowup.SpatialMollifierJets
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Order.Filter.Finite

/-! The spatial mollifiers converge in the uniform time norm on
continuous (L^2) trajectories, by contraction and compactness. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

/-- The same spatial kernel acts on each slice of a continuous path. -/
def spatialMollifiedTrace {I : Type*} [TopologicalSpace I] (n : ℕ) (v : C(I,L²)) : C(I,L²) :=
  ⟨fun t => spatialMollifier n (v t),(spatialMollifier n).continuous.comp v.continuous⟩

theorem spatialMollifiedTrace_tendsto {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (v : C(I,L²)) : Tendsto (fun n => spatialMollifiedTrace n v) atTop (𝓝 v) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨s,_,hf,hS⟩ := (isCompact_range v.continuous).finite_cover_balls
    (show 0 < ε/6 by positivity)
  have hPoint : ∀ᶠ n : ℕ in atTop, ∀ y ∈ s, dist (spatialMollifier n y) y < ε/6 :=
    hf.eventually_all.mpr fun y _ =>
      eventually_atTop.mpr (Metric.tendsto_atTop.mp (spatialMollifier_tendsto y) (ε/6) (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hPoint
  refine ⟨N,fun n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  obtain ⟨y,hys,ht⟩ := mem_iUnion₂.mp (hS (mem_range_self t))
  have hNear : ‖v t-y‖ < ε/6 := by simpa only [Metric.mem_ball,dist_eq_norm] using ht
  have hM := spatialMollifier_norm_apply_le n (v t-y)
  have hFirst : dist (spatialMollifier n (v t)) (spatialMollifier n y) ≤ ε/6 := by
    rw [dist_eq_norm,← map_sub]
    exact hM.trans hNear.le
  have hLast : dist y (v t) ≤ ε/6 := by rw [dist_comm,dist_eq_norm]; exact hNear.le
  change dist (spatialMollifier n (v t)) (v t) ≤ ε/2
  calc
    _ ≤ dist (spatialMollifier n (v t)) (spatialMollifier n y) +
        (dist (spatialMollifier n y) y + dist y (v t)) :=
      (dist_triangle _ (spatialMollifier n y) _).trans (add_le_add_right (dist_triangle _ y _) _)
    _ ≤ ε/2 := by linarith only [hFirst,hLast,(hN n hn y hys).le]

omit [CompleteSpace K] in
/-- Smoothing matching weak-derivative slices converges in the original
continuous trace norm. The actual smooth jet has all orders. -/
theorem spatialMollifierJet_continuousOn {T : ℝ} {F : ℝ → L²}
    (hF : ContinuousOn F (Icc 0 T)) (n : ℕ) (l : List Space) :
    ContinuousOn (fun t => spatialMollifierJet n l (F t)) (Icc 0 T) :=
  (spatialMollifierJet n l).continuous.comp_continuousOn hF

end ChaplyginBlowup
