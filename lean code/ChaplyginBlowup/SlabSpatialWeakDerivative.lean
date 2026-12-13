import ChaplyginBlowup.SlabSpatialTranslation
import ChaplyginBlowup.SpatialDifferenceDerivative
import ChaplyginBlowup.SpatialDifferenceLimit
import ChaplyginBlowup.HilbertL2Dominated
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A spatial weak derivative of each time slice gives the weak derivative
after grouping the same joint field with space as the outer variable. -/

noncomputable section

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

private def slabSpatialDifference {T : ℝ} (e : Space) (h : ℝ) (u : TimeL2 T SpatialL2) :=
  h⁻¹ • (slabSpatialTranslate T (h • e) u-u)

private theorem slabSpatialDifference_ae {T : ℝ} (e : Space) (h : ℝ) (u : TimeL2 T SpatialL2) :
    ∀ᵐ t ∂timeMeasure T, slabSpatialDifference e h u t = spatialDifference e h (u t) := by
  let A := (translateSpatialL2 (E := Space) (h • e)).toLinearIsometry.toContinuousLinearMap
  let v := slabSpatialTranslate T (h • e) u
  filter_upwards [A.coeFn_compLpL (μ := timeMeasure T) u,Lp.coeFn_sub v u,
    Lp.coeFn_smul h⁻¹ (v-u)] with t ht hSub hSm
  change v t = translateSpatialL2 (h • e) (u t) at ht
  change (v-u) t = v t-u t at hSub
  change slabSpatialDifference e h u t = h⁻¹ • (v-u) t at hSm
  rw [hSm,hSub,ht,spatialDifference]

private theorem slabSpatialSlices_difference {T : ℝ} (e : Space) (h : ℝ)
    (u : TimeL2 T SpatialL2) :
    slabSpatialSlices T (slabSpatialDifference e h u) = spatialDifference e h (slabSpatialSlices T u) := by
  simp only [slabSpatialDifference,map_smul,map_sub,slabSpatialSlices_translate,spatialDifference]

private theorem differenceStep_tendsto_punctured : Tendsto differenceStep atTop (𝓝[≠] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => (differenceStep_pos n).ne'⟩

set_option maxHeartbeats 12500000 in
theorem isSpatialWeakDerivative_slabSpatialSlices {T : ℝ} {e : Space}
    {u w : TimeL2 T SpatialL2}
    (hw : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (u t) (w t)) :
    IsSpatialWeakDerivative e (slabSpatialSlices T u) (slabSpatialSlices T w) := by
  let τ := timeMeasure T
  let Q (n : ℕ) := slabSpatialDifference e (differenceStep n) u
  have hQ (n : ℕ) : ∀ᵐ t ∂τ, Q n t = spatialDifference e (differenceStep n) (u t) :=
    slabSpatialDifference_ae e (differenceStep n) u
  let E (n : ℕ) := Q n-w
  have hE (n : ℕ) : ∀ᵐ t ∂τ,
      E n t = spatialDifference e (differenceStep n) (u t)-w t := by
    filter_upwards [Lp.coeFn_sub (Q n) w,hQ n] with t hs hq
    rw [show E n t = Q n t-w t from hs,hq]
  let B (t : ℝ) := 4*‖w t‖^2
  have hB : Integrable B τ := by
    simpa only [B,real_inner_self_eq_norm_sq] using
      (L2.integrable_inner (𝕜 := ℝ) w w).const_mul 4
  have hBd (n : ℕ) : ∀ᵐ t ∂τ, ‖E n t‖^2 ≤ B t := by
    filter_upwards [hw,hE n] with t ht hEn
    have h := (norm_sub_le (spatialDifference e (differenceStep n) (u t)) (w t)).trans
      (add_le_add (spatialDifference_norm_le_of_weakDerivative e (u t) (w t) ht (differenceStep n)) le_rfl)
    rw [← hEn] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by dsimp only [B]; ring)
  have hLim : ∀ᵐ t ∂τ, Tendsto (fun n => E n t) atTop (𝓝 (0:SpatialL2)) := by
    filter_upwards [hw,ae_all_iff.mpr hE] with t ht he
    have hd := (ht.hasDerivAt_translate 0).tendsto_slope_zero
    have h : Tendsto (fun s : ℝ => spatialDifference e s (u t)) (𝓝[≠] 0) (𝓝 (w t)) := by
      simpa only [zero_add,zero_smul,translateSpatialL2_zero,spatialDifference] using hd
    have hSub := (h.comp differenceStep_tendsto_punctured).sub (tendsto_const_nhds (x := w t))
    simpa only [Function.comp_def,he,sub_self] using hSub
  have hNorm := tendsto_hilbertL2_zero_of_dominated E B hB hBd hLim
  have hQlim : Tendsto Q atTop (𝓝 w) := by
    simpa only [E,sub_add_cancel,zero_add] using hNorm.add (tendsto_const_nhds (x := w))
  let P := slabSpatialSlices T
  have hMap (n : ℕ) : P (Q n) = spatialDifference e (differenceStep n) (P u) :=
    slabSpatialSlices_difference e (differenceStep n) u
  have hStrong : Tendsto (fun n => spatialDifference e (differenceStep n) (P u)) atTop (𝓝 (P w)) := by
    simpa only [Function.comp_def,hMap] using (P.continuous.tendsto w).comp hQlim
  intro φ
  exact tendsto_nhds_unique (((continuous_id.inner continuous_const).tendsto (P w)).comp hStrong)
    (spatialDifference_pairing_tendsto e (P u) φ)

set_option maxHeartbeats 5500000 in
/-- The spatial derivatives of the space-first field are derivatives of
its actual time slices. A single subsequence works for every spatial test. -/
theorem ae_isSpatialWeakDerivative_of_slabSpatialSlices {T : ℝ} {e : Space}
    {u w : TimeL2 T SpatialL2}
    (hw : IsSpatialWeakDerivative e (slabSpatialSlices T u) (slabSpatialSlices T w)) :
    ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (u t) (w t) := by
  let P := slabSpatialSlices T
  let Q (n : ℕ) := slabSpatialDifference e (differenceStep n) u
  have hD := (hw.hasDerivAt_translate 0).tendsto_slope_zero
  have h : Tendsto (fun s : ℝ => spatialDifference e s (P u)) (𝓝[≠] 0) (𝓝 (P w)) := by
    simpa only [zero_add,zero_smul,translateSpatialL2_zero,spatialDifference] using hD
  have hP : Tendsto (fun n => P (Q n)) atTop (𝓝 (P w)) := by
    simpa only [Q,P,slabSpatialSlices_difference,Function.comp_def] using h.comp differenceStep_tendsto_punctured
  have hQ : Tendsto Q atTop (𝓝 w) := by
    simpa only [Function.comp_def,P.symm_apply_apply] using (P.symm.continuous.tendsto (P w)).comp hP
  obtain ⟨k,hk,hSubseq⟩ := (tendstoInMeasure_of_tendsto_Lp hQ).exists_seq_tendsto_ae
  have hRep (n : ℕ) : ∀ᵐ t ∂timeMeasure T, Q n t = spatialDifference e (differenceStep n) (u t) :=
    slabSpatialDifference_ae e (differenceStep n) u
  filter_upwards [hSubseq,ae_all_iff.mpr hRep] with t ht hRt
  intro φ
  have hPair (n : ℕ) : ⟪Q (k n) t,spatialTestL2 φ⟫ =
      ⟪spatialDifference e (differenceStep (k n)) (u t),spatialTestL2 φ⟫ :=
    congrArg (fun z : SpatialL2 => ⟪z,spatialTestL2 φ⟫) (hRt (k n))
  have hL : Tendsto (fun n => ⟪Q (k n) t,spatialTestL2 φ⟫) atTop
      (𝓝 ⟪w t,spatialTestL2 φ⟫) :=
    ((continuous_id.inner continuous_const).tendsto (w t)).comp ht
  have hR := (spatialDifference_pairing_tendsto e (u t) φ).comp hk.tendsto_atTop
  exact tendsto_nhds_unique hL (by simpa only [Function.comp_def,hPair] using hR)

end ChaplyginBlowup.TimeSobolev
