import ChaplyginBlowup.RayHistoryH1Minimum

/-! The actual boundary action identity determines the unique history
minimum on its transverse affine endpoint class. -/

noncomputable section
open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev

theorem historyForm_minimum_of_boundary {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (hSym : ∀ t ∈ Icc 0 T, (H t).adjoint = H t)
    (hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w)
    (m : ℝ → Space) (u : H1 (E := Space) T)
    (hu₀ : trace hT u (leftEndpoint hT.le) = 0)
    (huTang : ∀ t : Icc (0:ℝ) T, ⟪m t,trace hT u t⟫ = 0)
    (V : Space)
    (hBoundary : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT w t⟫ = 0) →
      historyForm hT hH u w = ⟪V,trace hT w (rightEndpoint hT.le)⟫) :
    ∀ v : H1 (E := Space) T, trace hT v (leftEndpoint hT.le) = 0 →
      trace hT v (rightEndpoint hT.le) = trace hT u (rightEndpoint hT.le) →
      (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT v t⟫ = 0) →
      historyForm hT hH u u ≤ historyForm hT hH v v ∧
        (historyForm hT hH v v = historyForm hT hH u u ↔ v = u) := by
  have hStation (w : H1 (E := Space) T)
      (hw₀ : trace hT w (leftEndpoint hT.le) = 0)
      (hwT : trace hT w (rightEndpoint hT.le) = 0)
      (hwTang : ∀ t : Icc (0:ℝ) T, ⟪m t,trace hT w t⟫ = 0) :
      historyForm hT hH u w = 0 := by
    rw [hBoundary w hw₀ hwTang,hwT,inner_zero_right]
  intro v hv₀ hvT hvTang
  have hGap := historyForm_gap_of_stationary hT hH hSym hCoercive m u hu₀ huTang
    hStation v hv₀ hvT hvTang
  exact ⟨sub_nonneg.mp ((mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    (sq_nonneg ‖((v-u : H1 (E := Space) T) : Graph T Space).snd‖)).trans hGap.1),hGap.2⟩

end ChaplyginBlowup.Ray
