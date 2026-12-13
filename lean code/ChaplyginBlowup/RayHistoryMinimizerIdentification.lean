import ChaplyginBlowup.RayHistoryH1Minimum
import ChaplyginBlowup.TimeH1TraceInjective

/-! Identify the physical history and its fixed coordinates when two
actual constructions use the same transverse endpoint class. -/

noncomputable section
open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev

theorem historyForm_minimizer_eq {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (m : ℝ → Space) (Y : Space) (u v : H1 (E := Space) T)
    (hu₀ : trace hT u (leftEndpoint hT.le) = 0)
    (hv₀ : trace hT v (leftEndpoint hT.le) = 0)
    (huT : trace hT u (rightEndpoint hT.le) = Y)
    (hvT : trace hT v (rightEndpoint hT.le) = Y)
    (huTang : ∀ t : Icc (0:ℝ) T, ⟪m t,trace hT u t⟫ = 0)
    (hvTang : ∀ t : Icc (0:ℝ) T, ⟪m t,trace hT v t⟫ = 0)
    (hU : ∀ w : H1 (E := Space) T, trace hT w (leftEndpoint hT.le) = 0 →
      trace hT w (rightEndpoint hT.le) = Y →
      (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT w t⟫ = 0) →
      historyForm hT hH u u ≤ historyForm hT hH w w ∧
        (historyForm hT hH w w = historyForm hT hH u u ↔ w = u))
    (hV : ∀ w : H1 (E := Space) T, trace hT w (leftEndpoint hT.le) = 0 →
      trace hT w (rightEndpoint hT.le) = Y →
      (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT w t⟫ = 0) →
      historyForm hT hH v v ≤ historyForm hT hH w w) : v = u := by
  exact (hU v hv₀ hvT hvTang).2.mp
    (le_antisymm (hV u hu₀ huT huTang) (hU v hv₀ hvT hvTang).1)

theorem history_coordinates_eq_of_forward_trace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) (F : ℝ → Space →L[ℝ] Space)
    (hF : ∀ t ∈ Icc 0 T, IsUnit (F t)) (Q : E →ₗᵢ[ℝ] Space)
    (z₀ z₁ : H1 (E := E) T)
    (hTrace : ∀ t : Icc (0:ℝ) T, F t (Q (trace hT z₀ t)) = F t (Q (trace hT z₁ t))) :
    z₀ = z₁ := by
  exact H1_eq_of_trace_eq hT z₀ z₁ (ContinuousMap.ext fun t =>
    Q.injective ((ContinuousLinearMap.isUnit_iff_bijective.mp (hF t t.property)).injective (hTrace t)))

end ChaplyginBlowup.Ray
