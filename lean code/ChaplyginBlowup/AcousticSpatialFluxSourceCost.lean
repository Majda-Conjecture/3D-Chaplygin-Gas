import ChaplyginBlowup.AcousticOriginalSpatialFluxSource
import ChaplyginBlowup.AcousticMassSourceNorms
import ChaplyginBlowup.AcousticFluxRemainderTimeBound
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The scalar gradient and vector divergence of the actual convolution
error enter the ordinary acoustic source norm. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

local notation "Fibre" => WithLp 2 (ℝ × Space)

set_option maxHeartbeats 4000000 in
theorem ordinaryNorm_spatialFluxError_le {T : ℝ} (hT : 0 ≤ T)
    (E : TimeL2 T EnergySpace) (D : Fin 3 → TimeL2 T EnergySpace) :
    let τ := timeMeasure T
    let B := productL2Slices (E := Fibre) (μ := τ) (ν := (volume : Measure Space))
    let U : Variables ℝ :=
      ⟨fun z => ∑ i : Fin 3, (B.symm (D i) z).snd i,
        fun z => WithLp.toLp 2 (fun i : Fin 3 => (B.symm (D i) z).fst),
        fun z => (B.symm E z).fst⟩
    ordinaryNorm τ U.kinetic ≤ ENNReal.ofReal (2 * (Real.sqrt T * ∑ i : Fin 3, ‖D i‖)) := by
  intro τ B U
  let G (i : Fin 3) := B.symm (D i)
  let W (z : SpaceTime) := ∑ i : Fin 3, ‖G i z‖
  have hW (z : SpaceTime) : 0 ≤ W z := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hPoint (z : SpaceTime) : ‖U.kinetic z‖ ≤ 2 * ‖W z‖ := by
    have hp : |U.p z| ≤ W z := by
      change |∑ i : Fin 3, (G i z).snd i| ≤ W z
      rw [← Real.norm_eq_abs]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (PiLp.norm_apply_le (G i z).snd i).trans (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (G i z)))
    have he : U.q z = ∑ i : Fin 3, (G i z).fst • axis i := by
      apply PiLp.ext
      intro i
      change (G i z).fst = (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (∑ j : Fin 3, (G j z).fst • axis j)
      rw [map_sum]
      simp [axis,PiLp.single_apply,map_smul,smul_eq_mul,mul_ite]
    have hq : ‖U.q z‖ ≤ W z := by
      rw [he]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have ha : ‖axis i‖ = 1 := by simp [axis,PiLp.norm_single]
      rw [norm_smul,ha,mul_one]
      exact WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) (G i z)
    rw [Real.norm_of_nonneg (show 0 ≤ U.kinetic z from Real.sqrt_nonneg _),Real.norm_of_nonneg (hW z),two_mul]
    exact (U.kinetic_le_components z).trans (add_le_add hp hq)
  have hRate := ordinaryNorm_le_rate_of_ae (τ := τ) (by norm_num : (0:ℝ) ≤ 2) (Eventually.of_forall hPoint)
  have hg (i : Fin 3) : MemLp (fun z : SpaceTime => ‖G i z‖) 2 (τ.prod volume) := (Lp.memLp (G i)).norm
  have hWL : MemLp W 2 (τ.prod volume) := memLp_finsetSum Finset.univ (fun i _ => hg i)
  have heW : W = ∑ i : Fin 3, (fun z : SpaceTime => ‖G i z‖) := by
    funext z
    rw [Finset.sum_apply]
  have hNorm : lpNorm W 2 (τ.prod volume) ≤ ∑ i : Fin 3, ‖D i‖ := by
    rw [heW]
    apply (lpNorm_sum_le (fun i _ => hg i) (by norm_num)).trans
    apply Finset.sum_le_sum
    intro i _
    rw [lpNorm_norm (Lp.aestronglyMeasurable (G i)),← toReal_eLpNorm (Lp.aestronglyMeasurable (G i)),
      ← Lp.norm_def]
    exact (B.symm.norm_map (D i)).le
  have hs := ordinaryNorm_le_sqrtTime_mul_lpNorm hT hWL
  refine hRate.trans ((mul_le_mul_right hs (ENNReal.ofReal 2)).trans ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)) (by norm_num))

theorem ordinaryNorm_spatialFluxError_tendsto_zero {T : ℝ} (hT : 0 ≤ T)
    (E : ℕ → TimeL2 T EnergySpace) (D : Fin 3 → ℕ → TimeL2 T EnergySpace)
    (hD : ∀ i, Tendsto (D i) atTop (𝓝 0)) :
    let τ := timeMeasure T
    let B := productL2Slices (E := Fibre) (μ := τ) (ν := (volume : Measure Space))
    let U (n : ℕ) : Variables ℝ :=
      ⟨fun z => ∑ i : Fin 3, (B.symm (D i n) z).snd i,
        fun z => WithLp.toLp 2 (fun i : Fin 3 => (B.symm (D i n) z).fst),
        fun z => (B.symm (E n) z).fst⟩
    Tendsto (fun n => ordinaryNorm τ (U n).kinetic) atTop (𝓝 0) := by
  intro τ B U
  have hSum : Tendsto (fun n => ∑ i : Fin 3, ‖D i n‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [norm_zero,Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => (hD i).norm)
  have h := (hSum.const_mul (Real.sqrt T)).const_mul 2
  have hNorm : Tendsto (fun n => ENNReal.ofReal (2*(Real.sqrt T*∑ i : Fin 3, ‖D i n‖))) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hNorm
    (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall fun n => ordinaryNorm_spatialFluxError_le hT (E n) (fun i => D i n))

end ChaplyginBlowup.Acoustic
