import ChaplyginBlowup.RayHistoryFixedCarrierDifference
import ChaplyginBlowup.TimeAffineH1Graph

/-! The reference history is bounded by its actual affine endpoint lift.
All constants remain polynomial in the fixed-carrier coefficient bounds. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Ray
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem historyForm_fixedCarrier_abs_le {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (A dA : ℝ → E →L[ℝ] Space) (H : ℝ → Space →L[ℝ] Space)
    (hA : ContinuousOn A (Icc 0 T)) (hdA : ContinuousOn dA (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T))
    (hAB : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ B) (hdAB : ∀ t ∈ Icc 0 T, ‖dA t‖ ≤ B)
    (hHB : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ B)
    (L : H1 (E := E) T →L[ℝ] H1 (E := Space) T)
    (hL : ∀ u, (((L u : Graph T Space).fst : ℝ → Space) =ᵐ[timeMeasure T]
        fun t => A t ((u : Graph T E).fst t)) ∧
      (((L u : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
        fun t => dA t ((u : Graph T E).fst t)+A t ((u : Graph T E).snd t)))
    (u v : H1 (E := E) T)
    (hu : trace hT u (leftEndpoint hT.le) = 0)
    (hv : trace hT v (leftEndpoint hT.le) = 0) :
    |historyForm hT hH (L u) (L v)| ≤
      (B^2*(1+T)^2+B^3*T^2)*‖(u : Graph T E).snd‖*‖(v : Graph T E).snd‖ := by
  have hValue (z : H1 (E := E) T) (hz : trace hT z (leftEndpoint hT.le) = 0) :
      ‖(z : Graph T E).fst‖ ≤ T*‖(z : Graph T E).snd‖ :=
    H1_norm_value_le_time_mul_derivative hT z hz
  have hV (z : H1 (E := E) T) (hz : trace hT z (leftEndpoint hT.le) = 0) :
      ‖(L z : Graph T Space).fst‖ ≤ B*T*‖(z : Graph T E).snd‖ := by
    calc
      _ ≤ B*‖(z : Graph T E).fst‖ := timeOperator_norm_le A hAB _ _ (hL z).1
      _ ≤ B*(T*‖(z : Graph T E).snd‖) := mul_le_mul_of_nonneg_left (hValue z hz) hB
      _ = _ := by ring
  have hD (z : H1 (E := E) T) (hz : trace hT z (leftEndpoint hT.le) = 0) :
      ‖(L z : Graph T Space).snd‖ ≤ B*(1+T)*‖(z : Graph T E).snd‖ := by
    simpa only [mul_add,mul_one] using H1_derivative_norm_le_of_timeOperator hT hB
      A dA hA hdA hAB hdAB z (L z) hz (hL z).2
  calc
    _ ≤ _ := historyForm_abs_le hT hH hHB (L u) (L v)
    _ ≤ (B*(1+T)*‖(u : Graph T E).snd‖)*(B*(1+T)*‖(v : Graph T E).snd‖)+
        B*(B*T*‖(u : Graph T E).snd‖)*(B*T*‖(v : Graph T E).snd‖) := by
      gcongr
      · exact hD u hu
      · exact hD v hv
      · exact hV u hu
      · exact hV v hv
    _ = _ := by ring

/-- Stationarity against the actual affine lift controls the whole H¹
reference graph. The only terminal cost is the exact affine derivative norm. -/
theorem history_fixedCarrier_reference_bound {T K C : ℝ}
    (hT : 0 < T) (hK : 0 < K) (hC : 0 ≤ C)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (L : H1 (E := E) T →L[ℝ] H1 (E := Space) T)
    (z : H1 (E := E) T) (ξT : E)
    (hz₀ : trace hT z (leftEndpoint hT.le) = 0)
    (hzT : trace hT z (rightEndpoint hT.le) = ξT)
    (hStation : ∀ ζ : H1 (E := E) T,
      trace hT ζ (leftEndpoint hT.le) = 0 → trace hT ζ (rightEndpoint hT.le) = 0 →
      historyForm hT hH (L z) (L ζ) = 0)
    (hCoercive : K⁻¹*‖z‖^2 ≤ historyForm hT hH (L z) (L z))
    (hBound : ∀ w : H1 (E := E) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      |historyForm hT hH (L z) (L w)| ≤ C*‖(z : Graph T E).snd‖*‖(w : Graph T E).snd‖) :
    ‖z‖ ≤ K*C*(‖ξT‖/Real.sqrt T) := by
  let w := affineH1 T ξT
  have hw₀ : trace hT w (leftEndpoint hT.le) = 0 := by
    simp only [w,trace_affineH1,leftEndpoint,zero_div,zero_smul]
  have hwT : trace hT w (rightEndpoint hT.le) = ξT := by
    simp only [w,trace_affineH1,rightEndpoint,div_self hT.ne',one_smul]
  have hEq : historyForm hT hH (L z) (L z) = historyForm hT hH (L z) (L w) := by
    have h := hStation (z-w)
      (by simp only [map_sub,ContinuousMap.sub_apply,hz₀,hw₀,sub_self])
      (by simp only [map_sub,ContinuousMap.sub_apply,hzT,hwT,sub_self])
    simpa only [map_sub,historyForm_sub_right,sub_eq_zero] using h
  have hBudget : K⁻¹*‖z‖^2 ≤ C*‖z‖*(‖ξT‖/Real.sqrt T) := by
    calc
      _ ≤ _ := hCoercive
      _ = _ := hEq
      _ ≤ |historyForm hT hH (L z) (L w)| := le_abs_self _
      _ ≤ C*‖(z : Graph T E).snd‖*‖(w : Graph T E).snd‖ := hBound w hw₀
      _ ≤ _ := by
        rw [show w = affineH1 T ξT from rfl,affineH1_derivative_norm hT]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ (z : Graph T E)) hC)
          (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  · have hzPos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    apply (mul_le_mul_iff_right₀ hzPos).mp
    calc
      ‖z‖*‖z‖ = K*(K⁻¹*‖z‖^2) := by
        rw [← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul,pow_two]
      _ ≤ K*(C*‖z‖*(‖ξT‖/Real.sqrt T)) := mul_le_mul_of_nonneg_left hBudget hK.le
      _ = ‖z‖*(K*C*(‖ξT‖/Real.sqrt T)) := by ring

end ChaplyginBlowup.Ray
