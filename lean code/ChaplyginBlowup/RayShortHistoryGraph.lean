import ChaplyginBlowup.TimeRightDerivativeGraph
import ChaplyginBlowup.RayMovingPlaneProjection
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The actual piecewise linear cutoff of a moving transverse path. Its
corner is retained, with the genuine weak derivative in time H¹. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev

def shortHistoryPath (a L : ℝ) (p : ℝ → Space) (t : ℝ) : Space :=
  max 0 (L*(t-a)) • p t

theorem shortHistoryPath_zero {a L t : ℝ} (hL : 0 ≤ L) (ht : t ≤ a)
    (p : ℝ → Space) : shortHistoryPath a L p t = 0 := by
  simp only [shortHistoryPath, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr ht)),
    zero_smul]

theorem shortHistoryPath_eq {a L t : ℝ} (hL : 0 ≤ L) (ht : a ≤ t)
    (p : ℝ → Space) : shortHistoryPath a L p t = (L*(t-a)) • p t := by
  rw [shortHistoryPath, max_eq_right (mul_nonneg hL (sub_nonneg.mpr ht))]

theorem shortHistoryPath_right_derivative {a L t : ℝ} (hL : 0 ≤ L)
    {p : ℝ → Space} {dp : Space} (hp : HasDerivAt p dp t) :
    HasDerivWithinAt (shortHistoryPath a L p)
      (if a ≤ t then L • p t+(L*(t-a)) • dp else 0) (Ioi t) t := by
  by_cases ht : a ≤ t
  · rw [if_pos ht]
    have hScalar : HasDerivAt (fun s : ℝ => L*(s-a)) L t := by
      apply (((hasDerivAt_id t).sub_const a).const_mul L).congr_deriv
      exact mul_one L
    have hProd' : HasDerivAt (fun s => (L*(s-a)) • p s)
        (L • p t+(L*(t-a)) • dp) t := by
      apply (hScalar.smul hp).congr_deriv
      exact add_comm _ _
    exact hProd'.hasDerivWithinAt.congr
      (fun s hs => shortHistoryPath_eq hL (ht.trans hs.le) p)
      (shortHistoryPath_eq hL ht p)
  · rw [if_neg ht]
    have hEq : shortHistoryPath a L p =ᶠ[𝓝 t] fun _ => (0 : Space) := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge ht)] with s hs
      exact shortHistoryPath_zero hL hs.le p
    exact ((hasDerivAt_const t (0 : Space)).congr_of_eventuallyEq hEq).hasDerivWithinAt

/-- This constructs the actual time H¹ competitor; it does not assume a
graph for the cornered cutoff. The endpoint normalization is supplied later. -/
theorem exists_shortHistoryGraph {T a L : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hL : 0 ≤ L)
    {p dp : ℝ → Space} (hp : ContinuousOn p (Icc 0 T))
    (hdp : ContinuousOn dp (Icc 0 T))
    (hDeriv : ∀ t ∈ Icc 0 T, HasDerivAt p (dp t) t) :
    ∃ w : H1 (E := Space) T,
      (∀ t : Icc (0 : ℝ) T, trace hT w t = shortHistoryPath a L p t) ∧
      ((w : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
        (Ici a).indicator (fun t => L • p t+(L*(t-a)) • dp t) := by
  let q (t : ℝ) := L • p t+(L*(t-a)) • dp t
  have hq : ContinuousOn q (Icc 0 T) :=
    (hp.const_smul L).add
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn.smul hdp)
  have hMem : MemLp ((Ici a).indicator q) 2 (timeMeasure T) :=
    (memLp_of_continuousOn hq).indicator measurableSet_Ici
  apply exists_H1Graph_of_right_derivative hT
    (((continuous_const.max (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn).smul hp)
    (shortHistoryPath_zero hL ha p) hMem
  intro t ht
  change HasDerivWithinAt (shortHistoryPath a L p) (((Ici a).indicator q) t) (Ioi t) t
  rw [indicator]
  exact shortHistoryPath_right_derivative hL (hDeriv t (Ioo_subset_Icc_self ht))

end ChaplyginBlowup.Ray
