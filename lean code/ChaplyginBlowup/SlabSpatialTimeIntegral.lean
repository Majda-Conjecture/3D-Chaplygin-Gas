import ChaplyginBlowup.SpatialSliceIndicator
import ChaplyginBlowup.TimeConstrainedPrimitive

/-! The genuine temporal primitives act on almost every spatial fibre. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Interval

namespace ChaplyginBlowup.TimeSobolev

section Commute

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {T : ℝ}

set_option maxHeartbeats 1900000 in
private theorem map_forwardIntegral (hT : 0 ≤ T) (A : E →L[ℝ] F) (u : TimeL2 T E) :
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
  have ha : (P u : ℝ → F) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 t)] fun s => A (u s) :=
    hμ ▸ ae_restrict_of_ae (A.coeFn_compLpL u)
  have hInt : Integrable (u : ℝ → E) ((volume : Measure ℝ).restrict (Ioc 0 t)) := hμ ▸ hi.restrict
  rw [integral_congr_ae ha, A.integral_comp_comm hInt]

set_option maxHeartbeats 1900000 in
private theorem map_backwardIntegral (hT : 0 ≤ T) (A : E →L[ℝ] F) (u : TimeL2 T E) :
    A.compLpL 2 (timeMeasure T) (timeBackwardIntegral hT u) =
      timeBackwardIntegral hT (A.compLpL 2 (timeMeasure T) u) := by
  let P := A.compLpL 2 (timeMeasure T)
  let : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure, Real.volume_Ioc]⟩
  have hi : Integrable (u : ℝ → E) (timeMeasure T) :=
    memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent (by norm_num))
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (timeBackwardIntegral hT u), timeBackwardIntegral_ae hT u,
    timeBackwardIntegral_ae hT (P u), ae_restrict_mem measurableSet_Ioc] with t hp hEq hP ht
  change P (timeBackwardIntegral hT u) t = A (timeBackwardIntegral hT u t) at hp
  rw [hp,hEq,hP,intervalIntegral.integral_of_le ht.2,intervalIntegral.integral_of_le ht.2]
  have hμ : (timeMeasure T).restrict (Ioc t T) = (volume : Measure ℝ).restrict (Ioc t T) :=
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc ht.1.le le_rfl)
  have ha : (P u : ℝ → F) =ᵐ[(volume : Measure ℝ).restrict (Ioc t T)] fun s => A (u s) :=
    hμ ▸ ae_restrict_of_ae (A.coeFn_compLpL u)
  have hInt : Integrable (u : ℝ → E) ((volume : Measure ℝ).restrict (Ioc t T)) := hμ ▸ hi.restrict
  rw [integral_congr_ae ha, A.integral_comp_comm hInt]

end Commute

set_option maxHeartbeats 3600000 in
private theorem slabSpatialSlices_operator_of_indicator {T : ℝ}
    (A : TimeL2 T Space →L[ℝ] TimeL2 T Space)
    (B : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2)
    (hI : ∀ {s : Set Space} (hs : MeasurableSet s) (hm : (volume : Measure Space) s ≠ ∞)
      (c : TimeL2 T Space),
      B ((indicatorSpatialL2 hs hm).compLpL 2 (timeMeasure T) c) =
        (indicatorSpatialL2 hs hm).compLpL 2 (timeMeasure T) (A c))
    (u : TimeL2 T SpatialL2) :
    slabSpatialSlices T (B u) = A.compLpL 2 (volume : Measure Space) (slabSpatialSlices T u) := by
  let e := slabSpatialSlices T
  let D := A.compLpL 2 (volume : Measure Space)
  have hClosed : IsClosed {z : HilbertSpatialL2 (TimeL2 T Space) | e (B (e.symm z)) = D z} :=
    isClosed_eq (e.continuous.comp (B.continuous.comp e.symm.continuous)) D.continuous
  have hall : ∀ z : HilbertSpatialL2 (TimeL2 T Space), e (B (e.symm z)) = D z := by
    refine Lp.induction ENNReal.ofNat_ne_top (fun z => e (B (e.symm z)) = D z) ?_ ?_ hClosed
    · intro c s hs hm
      let i := indicatorSpatialL2 hs hm.ne
      have hInd := slabSpatialSlices_spaceIndicator hs hm.ne c
      have hInd' := slabSpatialSlices_spaceIndicator hs hm.ne (A c)
      change e (i.compLpL 2 (timeMeasure T) c) = indicatorConstLp 2 hs hm.ne c at hInd
      change e (i.compLpL 2 (timeMeasure T) (A c)) = indicatorConstLp 2 hs hm.ne (A c) at hInd'
      change e (B (e.symm (indicatorConstLp 2 hs hm.ne c))) = D (indicatorConstLp 2 hs hm.ne c)
      rw [← hInd,e.symm_apply_apply,hI]
      rw [hInd']
      apply Lp.ext
      rw [hInd]
      filter_upwards [A.coeFn_compLpL (μ := volume) (indicatorConstLp 2 hs hm.ne c),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hm.ne) (c := c),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hm.ne) (c := A c)] with x hx hc hAc
      change D (indicatorConstLp 2 hs hm.ne c) x = A (indicatorConstLp 2 hs hm.ne c x) at hx
      rw [hx,hc,hAc]
      by_cases h : x ∈ s
      · simp only [indicator_of_mem h]
      · simp only [indicator_of_notMem h,map_zero]
    · intro f g hf hg _ hF hG
      simp only [map_add,hF,hG]
  have h := hall (e u)
  rwa [e.symm_apply_apply] at h

/-- Forward time integration is pointwise on the inverted Bochner order. -/
theorem slabSpatialSlices_timeForwardIntegral {T : ℝ} (hT : 0 ≤ T) (u : TimeL2 T SpatialL2) :
    slabSpatialSlices T (timeForwardIntegral hT u) =
      (timeForwardIntegral (E := Space) hT).compLpL 2 (volume : Measure Space) (slabSpatialSlices T u) :=
  slabSpatialSlices_operator_of_indicator _ _ (fun hs hm c =>
    (map_forwardIntegral hT (indicatorSpatialL2 hs hm) c).symm) u

/-- The same identification holds for the backward integral. -/
theorem slabSpatialSlices_timeBackwardIntegral {T : ℝ} (hT : 0 ≤ T) (u : TimeL2 T SpatialL2) :
    slabSpatialSlices T (timeBackwardIntegral hT u) =
      (timeBackwardIntegral (E := Space) hT).compLpL 2 (volume : Measure Space) (slabSpatialSlices T u) :=
  slabSpatialSlices_operator_of_indicator _ _ (fun hs hm c =>
    (map_backwardIntegral hT (indicatorSpatialL2 hs hm) c).symm) u

end ChaplyginBlowup.TimeSobolev
