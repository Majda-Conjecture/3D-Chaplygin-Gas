import ChaplyginBlowup.HilbertWeakCluster
import ChaplyginBlowup.ProjectedSpatialMollifier
import ChaplyginBlowup.SpatialMollifierAdjoint
import ChaplyginBlowup.TimeStrongMultiplication

/-! The spatial mollifiers disappear in weak time L² limits of uniformly
bounded Friedrichs fields. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

/-- The spatial convolution acts at almost every time. -/
def timeL2_spatialMollifier (T : ℝ) (n : ℕ) : TimeL2 T L² →L[ℝ] TimeL2 T L² :=
  (spatialMollifier n).compLpL 2 (timeMeasure T)

set_option maxHeartbeats 2300000 in
theorem norm_timeL2_spatialMollifier_apply_le (T : ℝ) (n : ℕ) (u : TimeL2 T L²) :
    ‖timeL2_spatialMollifier T n u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
  apply eLpNorm_mono_ae
  filter_upwards [(spatialMollifier n).coeFn_compLpL (μ := timeMeasure T) u] with t ht
  change timeL2_spatialMollifier T n u t = spatialMollifier n (u t) at ht
  rw [ht]
  exact spatialMollifier_norm_apply_le n (u t)

set_option maxHeartbeats 1800000 in
theorem timeL2_spatialMollifier_tendsto {T : ℝ} (u : TimeL2 T L²) :
    Tendsto (fun n => timeL2_spatialMollifier T n u) atTop (𝓝 u) := by
  let μ := timeMeasure T
  let A (n : ℕ) (_ : ℝ) : L² →L[ℝ] L² := spatialMollifier n
  have hA (n : ℕ) : MemLp (A n) ∞ μ :=
    memLp_top_of_timeContinuousOn (T := T) (E := L² →L[ℝ] L²) (f := A n) continuousOn_const
  have hB (n : ℕ) : ∀ᵐ t ∂μ, ‖A n t‖ ≤ 1 := Eventually.of_forall fun _ =>
    opNorm_le_bound _ zero_le_one fun z => by
      simpa only [A,one_mul] using spatialMollifier_norm_apply_le n z
  obtain ⟨V,hV,hLim⟩ := exists_timeL2_limit_of_bounded_operator_action A hA hB
    (fun _ => ContinuousLinearMap.id ℝ L²)
    (Eventually.of_forall fun _ z => spatialMollifier_tendsto z) u
  have hEq : V = u := Lp.ext hV
  rw [hEq] at hLim
  refine hLim.congr' (Eventually.of_forall fun n => ?_)
  apply Lp.ext
  filter_upwards [boundedL2Multiplier_ae (hA n) u,
    (spatialMollifier n).coeFn_compLpL (μ := μ) u] with t h₁ h₂
  exact h₁.trans h₂.symm

set_option maxHeartbeats 1300000 in
theorem timeL2_spatialMollifier_inner {T : ℝ} (n : ℕ) (u v : TimeL2 T L²) :
    ⟪timeL2_spatialMollifier T n u,v⟫ = ⟪u,timeL2_spatialMollifier T n v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(spatialMollifier n).coeFn_compLpL (μ := timeMeasure T) u,
    (spatialMollifier n).coeFn_compLpL (μ := timeMeasure T) v] with t hU hV
  change ⟪timeL2_spatialMollifier T n u t,v t⟫ = ⟪u t,timeL2_spatialMollifier T n v t⟫
  simp only [timeL2_spatialMollifier,hU,hV]
  exact (spatialMollifier_inner n (u t) (v t)).symm

theorem tendsto_inner_timeL2_spatialMollifier_of_weak {T : ℝ} {l : Filter ℕ} (hl : l ≤ atTop)
    {U : ℕ → TimeL2 T L²} {u : TimeL2 T L²} {C : ℝ} (hU : ∀ n, ‖U n‖ ≤ C)
    (hLim : ∀ φ : TimeL2 T L², Tendsto (fun n => ⟪U n,φ⟫) l (𝓝 ⟪u,φ⟫))
    (φ : TimeL2 T L²) :
    Tendsto (fun n => ⟪timeL2_spatialMollifier T n (U n),φ⟫) l (𝓝 ⟪u,φ⟫) := by
  simpa only [timeL2_spatialMollifier_inner] using
    tendsto_inner_of_weak_strong hU hLim ((timeL2_spatialMollifier_tendsto φ).mono_left hl)

end ChaplyginBlowup.TimeSobolev
