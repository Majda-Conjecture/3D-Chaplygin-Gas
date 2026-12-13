import ChaplyginBlowup.RayHistoryH1Action
import ChaplyginBlowup.TimeSobolevCalculus
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The actual history action on the time Sobolev graph. The potential uses
the graph's continuous trace, and the kinetic term uses its weak derivative. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev

def historyPotential {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T)) :
    H1 (E := Space) T →ₗ[ℝ] TimeL2 T Space where
  toFun u := continuousTimeL2
    (hH.clm_apply ((trace hT u).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [continuousTimeL2_ae
      (hH.clm_apply ((trace hT (u+v)).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn),
      continuousTimeL2_ae (hH.clm_apply ((trace hT u).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn),
      continuousTimeL2_ae (hH.clm_apply ((trace hT v).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn),
      Lp.coeFn_add
        (continuousTimeL2 (hH.clm_apply ((trace hT u).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn))
        (continuousTimeL2 (hH.clm_apply ((trace hT v).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn))]
      with t huv hu hv hsum
    rw [huv, hsum, Pi.add_apply, hu, hv]
    simp only [Function.comp_apply, map_add, ContinuousMap.add_apply]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [continuousTimeL2_ae
      (hH.clm_apply ((trace hT (c • u)).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn),
      continuousTimeL2_ae (hH.clm_apply ((trace hT u).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn),
      Lp.coeFn_smul c
        (continuousTimeL2 (hH.clm_apply ((trace hT u).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn))]
      with t hcu hu hsmul
    change (continuousTimeL2 _) t = (c • continuousTimeL2 _) t
    rw [hcu, hsmul, Pi.smul_apply, hu]
    simp only [Function.comp_apply, map_smul, ContinuousMap.smul_apply]

theorem historyPotential_ae {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (u : H1 (E := Space) T) :
    (historyPotential hT hH u : ℝ → Space) =ᵐ[timeMeasure T]
      fun t => H t (traceExtension hT.le (trace hT u) t) :=
  continuousTimeL2_ae (f := fun t => H t (traceExtension hT.le (trace hT u) t))
    (hH.clm_apply ((trace hT u).continuous.comp (continuous_projIcc (h := hT.le))).continuousOn)

def historyForm {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (u w : H1 (E := Space) T) : ℝ :=
  ⟪(u : Graph T Space).snd, (w : Graph T Space).snd⟫ -
    ⟪historyPotential hT hH u, (w : Graph T Space).fst⟫

theorem historyForm_sub_left {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (u v w : H1 (E := Space) T) :
    historyForm hT hH (u-v) w = historyForm hT hH u w - historyForm hT hH v w := by
  simp only [historyForm, map_sub]
  change ⟪(u : Graph T Space).snd-(v : Graph T Space).snd, (w : Graph T Space).snd⟫ - _ = _
  rw [inner_sub_left, inner_sub_left]
  ring

theorem historyForm_sub_right {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (u v w : H1 (E := Space) T) :
    historyForm hT hH u (v-w) = historyForm hT hH u v - historyForm hT hH u w := by
  change ⟪(u : Graph T Space).snd, (v : Graph T Space).snd-(w : Graph T Space).snd⟫ -
    ⟪historyPotential hT hH u, (v : Graph T Space).fst-(w : Graph T Space).fst⟫ = _
  simp only [inner_sub_right, historyForm]
  ring

theorem historyForm_symm {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (hSym : ∀ t ∈ Icc 0 T, (H t).adjoint = H t)
    (u w : H1 (E := Space) T) : historyForm hT hH u w = historyForm hT hH w u := by
  have hPotential : ⟪historyPotential hT hH u, (w : Graph T Space).fst⟫ =
      ⟪historyPotential hT hH w, (u : Graph T Space).fst⟫ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
      historyPotential_ae hT hH u, historyPotential_ae hT hH w,
      trace_ae_eq hT u, trace_ae_eq hT w] with t ht hu hw hutr hwtr
    rw [hu, hw, hutr, hwtr]
    have hs := ContinuousLinearMap.adjoint_inner_left (H t)
      (traceExtension hT.le (trace hT w) t) (traceExtension hT.le (trace hT u) t)
    rw [hSym t (Ioc_subset_Icc_self ht)] at hs
    exact hs.trans (real_inner_comm _ _)
  rw [historyForm, historyForm, hPotential, real_inner_comm]

/-- This is the manuscript's integral action, with the weak time derivative
of the same graph. The potential is evaluated on its actual trace. -/
theorem historyForm_self_eq_integral {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (u : H1 (E := Space) T) :
    historyForm hT hH u u = ∫ t in 0..T,
      ‖(u : Graph T Space).snd t‖^2 -
        ⟪H t (traceExtension hT.le (trace hT u) t), traceExtension hT.le (trace hT u) t⟫ := by
  rw [historyForm, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner (u : Graph T Space).snd (u : Graph T Space).snd)
      (L2.integrable_inner (historyPotential hT hH u) (u : Graph T Space).fst),
    intervalIntegral.integral_of_le hT.le]
  apply integral_congr_ae
  filter_upwards [historyPotential_ae hT hH u, trace_ae_eq hT u] with t hpot htr
  rw [hpot, htr, real_inner_self_eq_norm_sq]

/-- The H¹ action agrees with the classical action when both the trace and
the weak derivative are identified with the given classical representatives. -/
theorem historyForm_eq_classical {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    {ξ dξ : ℝ → Space} (hdξ : ContinuousOn dξ (Icc 0 T))
    (u : H1 (E := Space) T)
    (huTrace : ∀ t : Icc (0 : ℝ) T, trace hT u t = ξ t)
    (huDeriv : (u : Graph T Space).snd = continuousTimeL2 hdξ) :
    historyForm hT hH u u = ∫ t in 0..T, ‖dξ t‖^2 - ⟪H t (ξ t), ξ t⟫ := by
  rw [historyForm_self_eq_integral, huDeriv,
    intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
    continuousTimeL2_ae hdξ] with t ht hderiv
  rw [hderiv, traceExtension, projIcc_of_mem _ (Ioc_subset_Icc_self ht), huTrace]

/-- The boundary identity for a classical Jacobi path, expressed in the
actual H¹ form. The test still ranges over the entire H¹ space. -/
theorem historyForm_eq_endpoint {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    {ξ dξ ddξ m : ℝ → Space} {normalForce : ℝ → ℝ}
    (hξ : ∀ t ∈ Icc 0 T, HasDerivAt ξ (dξ t) t)
    (hdξ : ∀ t ∈ Icc 0 T, HasDerivAt dξ (ddξ t) t)
    (hcddξ : ContinuousOn ddξ (Icc 0 T))
    (hODE : ∀ t ∈ Icc 0 T, ddξ t + H t (ξ t) = normalForce t • m t)
    (u : H1 (E := Space) T)
    (huTrace : ∀ t : Icc (0 : ℝ) T, trace hT u t = ξ t)
    (huDeriv : (u : Graph T Space).snd = continuousTimeL2
      (show ContinuousOn dξ (Icc 0 T) from fun t ht => (hdξ t ht).continuousAt.continuousWithinAt))
    (η : H1 (E := Space) T)
    (hη₀ : trace hT η (leftEndpoint hT.le) = 0)
    (hTangent : ∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT η t⟫ = 0) :
    historyForm hT hH u η = ⟪dξ T, trace hT η (rightEndpoint hT.le)⟫ := by
  have hcξ : ContinuousOn ξ (Icc 0 T) :=
    fun t ht => (hξ t ht).continuousAt.continuousWithinAt
  have hPotential : historyPotential hT hH u = continuousTimeL2 (hH.clm_apply hcξ) := by
    apply Lp.ext
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
      historyPotential_ae hT hH u, continuousTimeL2_ae (hH.clm_apply hcξ)] with t ht hu hξ'
    rw [hu, hξ', traceExtension, projIcc_of_mem _ (Ioc_subset_Icc_self ht), huTrace]
  rw [historyForm, huDeriv, hPotential]
  exact (history_endpoint_eq_H1_action hT hH hξ hdξ hcddξ hODE η hη₀ hTangent).symm

end ChaplyginBlowup.Ray
