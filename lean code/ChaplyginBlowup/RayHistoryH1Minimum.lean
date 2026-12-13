import ChaplyginBlowup.RayHistoryH1Form

/-! Coercivity makes the actual transverse stationary path the unique
minimizer on the full H¹ affine endpoint class. -/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev

/-- The action gap controls the genuine weak derivative of every H¹
competitor difference. In particular, equality determines the same graph. -/
theorem historyForm_gap_of_stationary {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (hSym : ∀ t ∈ Icc 0 T, (H t).adjoint = H t)
    (hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ) * ‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w)
    (m : ℝ → Space) (u : H1 (E := Space) T)
    (hu₀ : trace hT u (leftEndpoint hT.le) = 0)
    (huTang : ∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT u t⟫ = 0)
    (hStationary : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      trace hT w (rightEndpoint hT.le) = 0 →
      (∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT w t⟫ = 0) → historyForm hT hH u w = 0)
    (v : H1 (E := Space) T)
    (hv₀ : trace hT v (leftEndpoint hT.le) = 0)
    (hvT : trace hT v (rightEndpoint hT.le) = trace hT u (rightEndpoint hT.le))
    (hvTang : ∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT v t⟫ = 0) :
    (1/2:ℝ) * ‖((v-u : H1 (E := Space) T) : Graph T Space).snd‖^2 ≤
        historyForm hT hH v v - historyForm hT hH u u ∧
      (historyForm hT hH v v = historyForm hT hH u u ↔ v = u) := by
  have hw₀ : trace hT (v-u) (leftEndpoint hT.le) = 0 := by
    simp only [map_sub, ContinuousMap.sub_apply, hv₀, hu₀, sub_self]
  have hwT : trace hT (v-u) (rightEndpoint hT.le) = 0 := by
    simp only [map_sub, ContinuousMap.sub_apply, hvT, sub_self]
  have hwTang (t : Icc (0 : ℝ) T) : ⟪m t, trace hT (v-u) t⟫ = 0 := by
    simp only [map_sub, ContinuousMap.sub_apply, inner_sub_right, hvTang t, huTang t, sub_self]
  have hStation := hStationary (v-u) hw₀ hwT hwTang
  rw [historyForm_sub_right] at hStation
  have hGap : historyForm hT hH v v - historyForm hT hH u u =
      historyForm hT hH (v-u) (v-u) := by
    rw [historyForm_sub_left, historyForm_sub_right, historyForm_sub_right,
      historyForm_symm hT hH hSym v u]
    linarith only [hStation]
  have hBound := hCoercive (v-u) hw₀
  rw [← hGap] at hBound
  refine ⟨hBound, ⟨?_, fun h => h ▸ rfl⟩⟩
  intro hEqual
  have hD : ((v-u : H1 (E := Space) T) : Graph T Space).snd = 0 := by
    have hSq := sq_nonneg ‖((v-u : H1 (E := Space) T) : Graph T Space).snd‖
    rw [hEqual, sub_self] at hBound
    have hZ : ‖((v-u : H1 (E := Space) T) : Graph T Space).snd‖^2 = 0 := by
      linarith only [hBound, hSq]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hZ)
  have hGraph := H1_eq_primitiveGraph_of_left_zero hT (v-u) hw₀
  rw [hD] at hGraph
  have hZero : v-u = 0 := by
    apply Subtype.ext
    exact hGraph.trans (by
      simp only [primitiveGraph, map_zero]
      rfl)
  exact sub_eq_zero.mp hZero

/-- A classical transverse Jacobi trajectory produces the unique minimizer
among all time H¹ paths with its actual terminal displacement. -/
theorem exists_historyH1_minimizer_of_normal_equation {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (hSym : ∀ t ∈ Icc 0 T, (H t).adjoint = H t)
    (hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ) * ‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w)
    {ξ dξ ddξ m : ℝ → Space} {normalForce : ℝ → ℝ}
    (hξ₀ : ξ 0 = 0)
    (hξ : ∀ t ∈ Icc 0 T, HasDerivAt ξ (dξ t) t)
    (hdξ : ∀ t ∈ Icc 0 T, HasDerivAt dξ (ddξ t) t)
    (hcddξ : ContinuousOn ddξ (Icc 0 T))
    (hODE : ∀ t ∈ Icc 0 T, ddξ t + H t (ξ t) = normalForce t • m t)
    (hTang : ∀ t ∈ Icc 0 T, ⟪m t, ξ t⟫ = 0) :
    ∃ u : H1 (E := Space) T,
      (∀ t : Icc (0 : ℝ) T, trace hT u t = ξ t) ∧
      (u : Graph T Space).snd = continuousTimeL2
        (show ContinuousOn dξ (Icc 0 T) from fun t ht => (hdξ t ht).continuousAt.continuousWithinAt) ∧
      (∀ w : H1 (E := Space) T, trace hT w (leftEndpoint hT.le) = 0 →
        (∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT w t⟫ = 0) →
        historyForm hT hH u w = ⟪dξ T, trace hT w (rightEndpoint hT.le)⟫) ∧
      ∀ v : H1 (E := Space) T, trace hT v (leftEndpoint hT.le) = 0 →
        trace hT v (rightEndpoint hT.le) = ξ T →
        (∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT v t⟫ = 0) →
        historyForm hT hH u u ≤ historyForm hT hH v v ∧
          (historyForm hT hH v v = historyForm hT hH u u ↔ v = u) := by
  have hcξ : ContinuousOn ξ (Icc 0 T) :=
    fun t ht => (hξ t ht).continuousAt.continuousWithinAt
  have hcdξ : ContinuousOn dξ (Icc 0 T) :=
    fun t ht => (hdξ t ht).continuousAt.continuousWithinAt
  obtain ⟨u, _, huDeriv, huTrace⟩ := exists_timeTestGraph hT hcξ hcdξ hξ
  have hBoundary (w : H1 (E := Space) T)
      (hw₀ : trace hT w (leftEndpoint hT.le) = 0)
      (hwTang : ∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT w t⟫ = 0) :
      historyForm hT hH u w = ⟪dξ T, trace hT w (rightEndpoint hT.le)⟫ :=
    historyForm_eq_endpoint hT hH hξ hdξ hcddξ hODE u huTrace huDeriv w hw₀ hwTang
  refine ⟨u, huTrace, huDeriv, hBoundary, ?_⟩
  intro v hv₀ hvT hvTang
  have hu₀ : trace hT u (leftEndpoint hT.le) = 0 := (huTrace _).trans hξ₀
  have huTang (t : Icc (0 : ℝ) T) : ⟪m t, trace hT u t⟫ = 0 := by
    rw [huTrace]
    exact hTang t t.property
  have hStation (w : H1 (E := Space) T)
      (hw₀ : trace hT w (leftEndpoint hT.le) = 0)
      (hwT : trace hT w (rightEndpoint hT.le) = 0)
      (hwTang : ∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT w t⟫ = 0) :
      historyForm hT hH u w = 0 := by
    rw [hBoundary w hw₀ hwTang, hwT, inner_zero_right]
  have h := historyForm_gap_of_stationary hT hH hSym hCoercive m u hu₀ huTang
    hStation v hv₀ (hvT.trans (huTrace (rightEndpoint hT.le)).symm) hvTang
  have hNonneg := mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    (sq_nonneg ‖((v-u : H1 (E := Space) T) : Graph T Space).snd‖)
  exact ⟨by linarith only [h.1, hNonneg], h.2⟩

end ChaplyginBlowup.Ray
