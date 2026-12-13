import ChaplyginBlowup.TimeSobolevCalculus
import ChaplyginBlowup.TimeSobolevMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Restriction of time graphs to a fixed closed spatial subspace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology

namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

/-- A fixed linear constraint on an (H¹) function also holds for its
actual weak derivative. -/
theorem H1_derivative_mem_ker_of_value (hT : 0 < T) (A : E →L[ℝ] F) (w : H1 (E := E) T)
    (h : ∀ᵐ t ∂timeMeasure T, A ((w : Graph T E).fst t) = 0) :
    ∀ᵐ t ∂timeMeasure T, A ((w : Graph T E).snd t) = 0 := by
  let u := traceExtension hT.le (trace hT w)
  have hc : Continuous u := (trace hT w).continuous.comp continuous_projIcc
  have h0 : (fun t => A (u t)) =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)] (fun _ => 0) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [h, trace_ae_eq hT w] with t ht hr
    change (w : Graph T E).fst t = u t at hr
    rw [← hr]
    exact ht
  have he := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne h0
    (A.continuous.comp hc).continuousOn continuousOn_const
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
    change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), t ∈ Ioo 0 T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hTime, traceExtension_hasDerivAt_ae hT w] with t ht hd
  have hd' : HasDerivAt (fun s => A (u s)) (A ((w : Graph T E).snd t)) t :=
    A.hasFDerivAt.comp_hasDerivAt t hd
  have hu : (fun _ : ℝ => (0 : F)) =ᶠ[𝓝 t] fun s => A (u s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (he (Ioo_subset_Icc_self hs)).symm
  exact hd'.deriv.symm.trans (((hasDerivAt_const t (0 : F)).congr_of_eventuallyEq hu.symm).deriv)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
set_option maxHeartbeats 950000 in
/-- If the values of a genuine two-endpoint path lie in a fixed closed
subspace, the whole graph comes from that subspace. -/
theorem exists_H10_submodule_graph (hT : 0 < T) (V : Submodule ℝ E) [CompleteSpace V]
    (w : Graph T E) (hw : w ∈ H10 (E := E) T)
    (h : ∀ᵐ t ∂timeMeasure T, w.fst t ∈ V) :
    ∃ z : Graph T V, z ∈ H10 (E := V) T ∧ mapGraph T V.subtypeL z = w := by
  let A : E →L[ℝ] E := 1 - V.starProjection
  have h0 : ∀ᵐ t ∂timeMeasure T, A (w.fst t) = 0 := by
    filter_upwards [h] with t ht
    change w.fst t - V.starProjection (w.fst t) = 0
    rw [V.starProjection_eq_self_iff.mpr ht, sub_self]
  let w₁ : H1 (E := E) T := ⟨w, H10_le_H1 T hw⟩
  have h1 : ∀ᵐ t ∂timeMeasure T, V.starProjection (w.snd t) = w.snd t := by
    filter_upwards [H1_derivative_mem_ker_of_value hT A w₁ h0] with t ht
    change w.snd t - V.starProjection (w.snd t) = 0 at ht
    exact (sub_eq_zero.mp ht).symm
  let P := V.orthogonalProjectionOnto
  let I := V.subtypeL
  let z := mapGraph T P w
  refine ⟨z, mapGraph_mem_H10 T P hw, ?_⟩
  have hEq (q : TimeL2 T E) (hq : ∀ᵐ t ∂timeMeasure T, V.starProjection (q t) = q t) :
      I.compLpL 2 (timeMeasure T) (P.compLpL 2 (timeMeasure T) q) = q := by
    apply Lp.ext
    filter_upwards [P.coeFn_compLpL (p := 2) q,
      I.coeFn_compLpL (p := 2) (P.compLpL 2 (timeMeasure T) q), hq] with t hP hI ht
    rw [hI, hP]
    exact ht
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change (mapGraph T I (mapGraph T P w)).fst = w.fst
    rw [mapGraph_fst, mapGraph_fst]
    exact hEq w.fst (h.mono fun _ ht => V.starProjection_eq_self_iff.mpr ht)
  · change (mapGraph T I (mapGraph T P w)).snd = w.snd
    rw [mapGraph_snd, mapGraph_snd]
    exact hEq w.snd h1

end ChaplyginBlowup.TimeSobolev
