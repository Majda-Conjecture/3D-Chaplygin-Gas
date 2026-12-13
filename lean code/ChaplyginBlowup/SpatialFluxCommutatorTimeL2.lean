import ChaplyginBlowup.SpatialFriedrichs
import ChaplyginBlowup.TimeStrongMultiplication

/-! The undifferentiated error of the same spatial flux convolution, in
the time-slab energy space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology

namespace ChaplyginBlowup

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

/-- For a continuous path of bounded spatial multiplication operators, the
undifferentiated flux error is represented by the actual commutator and
converges strongly on the closed slab. -/
theorem spatialMollifier_commutator_timeL2_zero {T : ℝ}
    (M : ℝ → L² →L[ℝ] L²) (hM : ContinuousOn M (Icc 0 T))
    (u : TimeL2 T L²) :
    let J (n : ℕ) := spatialMollifier (K := K) n
    ∃ E : ℕ → TimeL2 T L²,
      (∀ n, ∀ᵐ t ∂timeMeasure T, E n t = J n (M t (u t)) - M t (J n (u t))) ∧
      Tendsto E atTop (𝓝 0) := by
  intro J
  let A (n : ℕ) (t : ℝ) := (J n).comp (M t) - (M t).comp (J n)
  have hAc (n : ℕ) : ContinuousOn (A n) (Icc 0 T) :=
    (continuousOn_const.clm_comp hM).sub (hM.clm_comp continuousOn_const)
  let hA (n : ℕ) : MemLp (A n) ∞ (timeMeasure T) :=
    memLp_top_of_timeContinuousOn (T := T) (E := L² →L[ℝ] L²) (f := A n) (hAc n)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn (f := M) hM
  have hB (n : ℕ) : ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ C+C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
      with t ht
    have hn : ‖J n‖ ≤ 1 := spatialMollifier_norm_le n
    have hm := hC t (Ioc_subset_Icc_self ht)
    have hL : ‖(J n).comp (M t)‖ ≤ C := ((J n).opNorm_comp_le (M t)).trans
      ((mul_le_of_le_one_left (norm_nonneg (M t)) hn).trans hm)
    have hR : ‖(M t).comp (J n)‖ ≤ C := ((M t).opNorm_comp_le (J n)).trans
      ((mul_le_of_le_one_right (norm_nonneg (M t)) hn).trans hm)
    exact (norm_sub_le ((J n).comp (M t)) ((M t).comp (J n))).trans (add_le_add hL hR)
  have hPoint (t : ℝ) (z : L²) : Tendsto (fun n => A n t z) atTop (𝓝 (0 : L²)) := by
    simpa only [A,sub_apply,comp_apply,Function.comp_def,sub_self] using
      (spatialMollifier_tendsto (M t z)).sub ((M t).continuous.tendsto z |>.comp (spatialMollifier_tendsto z))
  obtain ⟨v,hv,hLim⟩ := exists_timeL2_limit_of_bounded_operator_action A hA hB
    (fun _ => 0) (Eventually.of_forall fun t z => by simpa only [zero_apply] using hPoint t z) u
  have he : v = 0 := by
    apply Lp.ext
    filter_upwards [hv,Lp.coeFn_zero L² 2 (timeMeasure T)] with t h₁ h₂
    simpa only [zero_apply,h₂,Pi.zero_apply] using h₁
  rw [he] at hLim
  exact ⟨fun n => boundedL2Multiplier (hA n) u,fun n => boundedL2Multiplier_ae (hA n) u,hLim⟩

end ChaplyginBlowup
