import ChaplyginBlowup.RayHistoryFixedCarrierDifference

/-! Comparison on the common affine endpoint class. This estimate consumes
actual stationarity and form-difference bounds; it does not assume the
conclusion as a label-stability hypothesis. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Ray
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The two fixed-carrier stationary equations give the precise difference
equation. Coercivity then controls the entire H¹ graph difference. -/
theorem history_fixedCarrier_stationary_difference_bound {T K D : ℝ}
    (hT : 0 < T) (hK : 0 < K) (hD : 0 ≤ D)
    {H₀ H₁ : ℝ → Space →L[ℝ] Space}
    (hH₀ : ContinuousOn H₀ (Icc 0 T)) (hH₁ : ContinuousOn H₁ (Icc 0 T))
    (L₀ L₁ : H1 (E := E) T →L[ℝ] H1 (E := Space) T)
    (z₀ z₁ : H1 (E := E) T)
    (hz₀ : trace hT z₀ (leftEndpoint hT.le) = 0)
    (hz₁ : trace hT z₁ (leftEndpoint hT.le) = 0)
    (hEnd : trace hT z₁ (rightEndpoint hT.le) = trace hT z₀ (rightEndpoint hT.le))
    (hStation₀ : ∀ ζ : H1 (E := E) T,
      trace hT ζ (leftEndpoint hT.le) = 0 → trace hT ζ (rightEndpoint hT.le) = 0 →
      historyForm hT hH₀ (L₀ z₀) (L₀ ζ) = 0)
    (hStation₁ : ∀ ζ : H1 (E := E) T,
      trace hT ζ (leftEndpoint hT.le) = 0 → trace hT ζ (rightEndpoint hT.le) = 0 →
      historyForm hT hH₁ (L₁ z₁) (L₁ ζ) = 0)
    (hCoercive : ∀ ζ : H1 (E := E) T,
      trace hT ζ (leftEndpoint hT.le) = 0 → trace hT ζ (rightEndpoint hT.le) = 0 →
      K⁻¹*‖ζ‖^2 ≤ historyForm hT hH₁ (L₁ ζ) (L₁ ζ))
    (hDifference : ∀ ζ : H1 (E := E) T,
      trace hT ζ (leftEndpoint hT.le) = 0 → trace hT ζ (rightEndpoint hT.le) = 0 →
      |historyForm hT hH₁ (L₁ z₀) (L₁ ζ)-historyForm hT hH₀ (L₀ z₀) (L₀ ζ)| ≤
        D*‖(ζ : Graph T E).snd‖) :
    (∀ ζ : H1 (E := E) T,
      trace hT ζ (leftEndpoint hT.le) = 0 → trace hT ζ (rightEndpoint hT.le) = 0 →
      historyForm hT hH₁ (L₁ (z₁-z₀)) (L₁ ζ) =
        historyForm hT hH₀ (L₀ z₀) (L₀ ζ)-historyForm hT hH₁ (L₁ z₀) (L₁ ζ)) ∧
      ‖z₁-z₀‖ ≤ K*D := by
  have hEquation (ζ : H1 (E := E) T)
      (hζ₀ : trace hT ζ (leftEndpoint hT.le) = 0)
      (hζT : trace hT ζ (rightEndpoint hT.le) = 0) :
      historyForm hT hH₁ (L₁ (z₁-z₀)) (L₁ ζ) =
        historyForm hT hH₀ (L₀ z₀) (L₀ ζ)-historyForm hT hH₁ (L₁ z₀) (L₁ ζ) := by
    rw [map_sub,historyForm_sub_left,hStation₁ ζ hζ₀ hζT,hStation₀ ζ hζ₀ hζT]
  refine ⟨hEquation,?_⟩
  let w := z₁-z₀
  have hw₀ : trace hT w (leftEndpoint hT.le) = 0 := by
    simp only [w,map_sub,ContinuousMap.sub_apply,hz₁,hz₀,sub_self]
  have hwT : trace hT w (rightEndpoint hT.le) = 0 := by
    simp only [w,map_sub,ContinuousMap.sub_apply,hEnd,sub_self]
  have hAction : historyForm hT hH₁ (L₁ w) (L₁ w) ≤ D*‖w‖ := by
    calc
      _ = historyForm hT hH₀ (L₀ z₀) (L₀ w)-historyForm hT hH₁ (L₁ z₀) (L₁ w) := hEquation w hw₀ hwT
      _ ≤ |historyForm hT hH₀ (L₀ z₀) (L₀ w)-historyForm hT hH₁ (L₁ z₀) (L₁ w)| := le_abs_self _
      _ ≤ D*‖(w : Graph T E).snd‖ := by rw [abs_sub_comm]; exact hDifference w hw₀ hwT
      _ ≤ D*‖w‖ := mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ (w : Graph T E)) hD
  have hBound := (hCoercive w hw₀ hwT).trans hAction
  change ‖w‖ ≤ K*D
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    exact mul_nonneg hK.le hD
  · have hwPos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    apply (mul_le_mul_iff_right₀ hwPos).mp
    calc
      ‖w‖*‖w‖ = K*(K⁻¹*‖w‖^2) := by
        rw [← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul,pow_two]
      _ ≤ K*(D*‖w‖) := mul_le_mul_of_nonneg_left hBound hK.le
      _ = ‖w‖*(K*D) := by ring

end ChaplyginBlowup.Ray
