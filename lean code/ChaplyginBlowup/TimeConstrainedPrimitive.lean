import ChaplyginBlowup.TimeBackwardIntegral
import ChaplyginBlowup.TimeSubspaceProjection
import ChaplyginBlowup.TimeClosedSubspace

/-! The exact primitive map on zero-mean paths in a fixed spatial subspace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Interval ENNReal

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ}

set_option maxHeartbeats 1900000 in
theorem compLpL_timeForwardIntegral_commutes (hT : 0 ≤ T) (A : E →L[ℝ] E) (u : TimeL2 T E) :
    A.compLpL 2 (timeMeasure T) (timeForwardIntegral hT u) =
      timeForwardIntegral hT (A.compLpL 2 (timeMeasure T) u) := by
  let P := A.compLpL 2 (timeMeasure T)
  let : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure, Real.volume_Ioc]⟩
  have hi : Integrable (u : ℝ → E) (timeMeasure T) :=
    memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent (by norm_num))
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (timeForwardIntegral hT u), timeForwardIntegral_ae hT u,
    timeForwardIntegral_ae hT (P u), ae_restrict_mem measurableSet_Ioc] with t hp hEq hP ht
  change P (timeForwardIntegral hT u) t = A (timeForwardIntegral hT u t) at hp
  rw [hp,hEq,hP,intervalIntegral.integral_of_le ht.1.le,intervalIntegral.integral_of_le ht.1.le]
  have hμ : (timeMeasure T).restrict (Ioc 0 t) = (volume : Measure ℝ).restrict (Ioc 0 t) :=
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2)
  have ha : (P u : ℝ → E) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 t)] fun s => A (u s) :=
    hμ ▸ ae_restrict_of_ae (A.coeFn_compLpL u)
  have hInt : Integrable (u : ℝ → E) ((volume : Measure ℝ).restrict (Ioc 0 t)) := hμ ▸ hi.restrict
  rw [integral_congr_ae ha, A.integral_comp_comm hInt]

/-- Two-endpoint paths in the fixed label space are exactly the primitives
of mean-zero derivatives in the same space. -/
theorem H10_timeSubspace_iff_primitive (hT : 0 < T) (V : Submodule ℝ E) [CompleteSpace V] (w : Graph T E) :
    (w ∈ H10 (E := E) T ∧ w.fst ∈ timeSubspace V T) ↔
      (w.snd ∈ meanZeroTimeSubspace hT.le V ∧ w.fst = timeForwardIntegral hT.le w.snd) := by
  constructor
  · rintro ⟨hw,hv⟩
    obtain ⟨hd,he⟩ := H10_eq_forwardIntegralGraph hT (⟨w,hw⟩ : H10 (E := E) T)
    refine ⟨⟨hd,(mem_timeSubspace_iff V w.snd).mpr ?_⟩,he⟩
    let A : E →L[ℝ] E := 1 - V.starProjection
    have hA : ∀ᵐ t ∂timeMeasure T, A (w.fst t) = 0 := by
      filter_upwards [(mem_timeSubspace_iff V w.fst).mp hv] with t ht
      change w.fst t - V.starProjection (w.fst t) = 0
      rw [V.starProjection_eq_self_iff.mpr ht,sub_self]
    filter_upwards [H1_derivative_mem_ker_of_value hT A (⟨w,H10_le_H1 T hw⟩ : H1 (E := E) T) hA]
      with t ht
    change w.snd t - V.starProjection (w.snd t) = 0 at ht
    exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp ht).symm
  · rintro ⟨hd,he⟩
    have h0 : totalTimeIntegral hT.le w.snd = 0 := hd.1
    have hw : w = WithLp.toLp 2 (timeForwardIntegral hT.le w.snd,w.snd) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext he rfl
    refine ⟨?_,?_⟩
    · rw [hw]
      exact timeForwardIntegral_mem_H10 hT w.snd h0
    · have hP : pointwiseTimeProjection V T w.snd = w.snd :=
        (sub_eq_zero.mp (show w.snd - pointwiseTimeProjection V T w.snd = 0 from hd.2)).symm
      have hComm := compLpL_timeForwardIntegral_commutes hT.le V.starProjection w.snd
      change pointwiseTimeProjection V T (timeForwardIntegral hT.le w.snd) =
        timeForwardIntegral hT.le (pointwiseTimeProjection V T w.snd) at hComm
      rw [hP, ← he] at hComm
      change w.fst - pointwiseTimeProjection V T w.fst = 0
      rw [hComm,sub_self]

/-- The same (T/π) bound remains valid after imposing both constraints. -/
theorem timeForwardIntegral_meanZeroSubspace_norm_le (hT : 0 < T)
    (V : Submodule ℝ E) [CompleteSpace V] :
    ‖(timeForwardIntegral hT.le).comp (meanZeroTimeSubspace hT.le V).starProjection‖ ≤ T / Real.pi := by
  rw [meanZeroTimeSubspace_projection hT V, ← comp_assoc]
  have hP : ‖pointwiseTimeProjection V T‖ ≤ 1 := by
    rw [pointwiseTimeProjection_eq_starProjection V]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun w => by simpa only [one_mul] using (timeSubspace V T).norm_starProjection_apply_le w)
  exact (opNorm_comp_le _ _).trans
    ((mul_le_mul (timeForwardIntegral_meanZero_norm_le (E := E) hT) hP
      (norm_nonneg (pointwiseTimeProjection V T)) (by positivity)).trans_eq (mul_one _))

end ChaplyginBlowup.TimeSobolev
