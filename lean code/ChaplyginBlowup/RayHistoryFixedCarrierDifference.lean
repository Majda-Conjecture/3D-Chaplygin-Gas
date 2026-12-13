import ChaplyginBlowup.RayHistoryFormDifference
import ChaplyginBlowup.TimeOperatorH1Difference

/-! Polynomial control of the actual pulled-back history form. The two
maps act on the same H¹ paths; the bound contains one coefficient variation. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Ray
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Compare the history forms after actual H¹ multiplication by two
coefficient families. There is no short-time smallness assumption. -/
theorem historyForm_fixedCarrier_difference_le {T C δ : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (A B dA dB : ℝ → E →L[ℝ] Space) (H K : ℝ → Space →L[ℝ] Space)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hdA : ContinuousOn dA (Icc 0 T)) (hdB : ContinuousOn dB (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T)) (hK : ContinuousOn K (Icc 0 T))
    (hAC : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ C) (hBC : ∀ t ∈ Icc 0 T, ‖B t‖ ≤ C)
    (hdAC : ∀ t ∈ Icc 0 T, ‖dA t‖ ≤ C) (hdBC : ∀ t ∈ Icc 0 T, ‖dB t‖ ≤ C)
    (hHC : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ C)
    (hAB : ∀ t ∈ Icc 0 T, ‖A t-B t‖ ≤ δ)
    (hdAB : ∀ t ∈ Icc 0 T, ‖dA t-dB t‖ ≤ δ)
    (hHK : ∀ t ∈ Icc 0 T, ‖H t-K t‖ ≤ δ)
    (L₁ L₂ : H1 (E := E) T →L[ℝ] H1 (E := Space) T)
    (hL₁ : ∀ u, (((L₁ u : Graph T Space).fst : ℝ → Space) =ᵐ[timeMeasure T]
        fun t => A t ((u : Graph T E).fst t)) ∧
      (((L₁ u : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
        fun t => dA t ((u : Graph T E).fst t)+A t ((u : Graph T E).snd t)))
    (hL₂ : ∀ u, (((L₂ u : Graph T Space).fst : ℝ → Space) =ᵐ[timeMeasure T]
        fun t => B t ((u : Graph T E).fst t)) ∧
      (((L₂ u : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
        fun t => dB t ((u : Graph T E).fst t)+B t ((u : Graph T E).snd t)))
    (u v : H1 (E := E) T)
    (hu : trace hT u (leftEndpoint hT.le) = 0)
    (hv : trace hT v (leftEndpoint hT.le) = 0) :
    |historyForm hT hH (L₁ u) (L₁ v)-historyForm hT hK (L₂ u) (L₂ v)| ≤
      (2*C*(1+T)^2+3*C^2*T^2)*δ*‖(u : Graph T E).snd‖*‖(v : Graph T E).snd‖ := by
  have hValue (z : H1 (E := E) T) (hz : trace hT z (leftEndpoint hT.le) = 0) :
      ‖(z : Graph T E).fst‖ ≤ T*‖(z : Graph T E).snd‖ :=
    H1_norm_value_le_time_mul_derivative hT z hz
  have hV₁ (z : H1 (E := E) T) (hz : trace hT z (leftEndpoint hT.le) = 0) :
      ‖(L₁ z : Graph T Space).fst‖ ≤ C*T*‖(z : Graph T E).snd‖ := by
    calc
      _ ≤ C*‖(z : Graph T E).fst‖ := timeOperator_norm_le A hAC _ _ (hL₁ z).1
      _ ≤ C*(T*‖(z : Graph T E).snd‖) := mul_le_mul_of_nonneg_left (hValue z hz) hC
      _ = _ := by ring
  have hV₂ (z : H1 (E := E) T) (hz : trace hT z (leftEndpoint hT.le) = 0) :
      ‖(L₂ z : Graph T Space).fst‖ ≤ C*T*‖(z : Graph T E).snd‖ := by
    calc
      _ ≤ C*‖(z : Graph T E).fst‖ := timeOperator_norm_le B hBC _ _ (hL₂ z).1
      _ ≤ C*(T*‖(z : Graph T E).snd‖) := mul_le_mul_of_nonneg_left (hValue z hz) hC
      _ = _ := by ring
  have hD₁ (z : H1 (E := E) T) (hz : trace hT z (leftEndpoint hT.le) = 0) :
      ‖(L₁ z : Graph T Space).snd‖ ≤ C*(1+T)*‖(z : Graph T E).snd‖ := by
    simpa only [mul_add,mul_one] using H1_derivative_norm_le_of_timeOperator hT hC
      A dA hA hdA hAC hdAC z (L₁ z) hz (hL₁ z).2
  have hD₂ (z : H1 (E := E) T) (hz : trace hT z (leftEndpoint hT.le) = 0) :
      ‖(L₂ z : Graph T Space).snd‖ ≤ C*(1+T)*‖(z : Graph T E).snd‖ := by
    simpa only [mul_add,mul_one] using H1_derivative_norm_le_of_timeOperator hT hC
      B dB hB hdB hBC hdBC z (L₂ z) hz (hL₂ z).2
  have hΔV (z : H1 (E := E) T) (hz : trace hT z (leftEndpoint hT.le) = 0) :
      ‖((L₁ z-L₂ z : H1 (E := Space) T) : Graph T Space).fst‖ ≤ δ*T*‖(z : Graph T E).snd‖ := by
    calc
      _ ≤ δ*‖(z : Graph T E).fst‖ := timeOperator_sub_norm_le A B hAB _ _ _ (hL₁ z).1 (hL₂ z).1
      _ ≤ δ*(T*‖(z : Graph T E).snd‖) := mul_le_mul_of_nonneg_left (hValue z hz) hδ
      _ = _ := by ring
  have hΔD (z : H1 (E := E) T) (hz : trace hT z (leftEndpoint hT.le) = 0) :
      ‖((L₁ z-L₂ z : H1 (E := Space) T) : Graph T Space).snd‖ ≤ δ*(1+T)*‖(z : Graph T E).snd‖ := by
    simpa only [mul_add,mul_one] using H1_derivative_difference_norm_le hT hδ
      A B dA dB hA hB hdA hdB hAB hdAB z (L₁ z) (L₂ z) hz (hL₁ z).2 (hL₂ z).2
  let N := ‖(u : Graph T E).snd‖
  let M := ‖(v : Graph T E).snd‖
  have hT₀ := hT.le
  calc
    _ ≤ _ := historyForm_sub_le hT hH hK hHC hHK (L₁ u) (L₁ v) (L₂ u) (L₂ v)
    _ ≤ (δ*(1+T)*N*(C*(1+T)*M)+C*(δ*T*N)*(C*T*M))+
        (C*(1+T)*N*(δ*(1+T)*M)+C*(C*T*N)*(δ*T*M))+δ*(C*T*N)*(C*T*M) := by
      gcongr
      · exact hΔD u hu
      · exact hD₁ v hv
      · exact hΔV u hu
      · exact hV₁ v hv
      · exact hD₂ u hu
      · exact hΔD v hv
      · exact hV₂ u hu
      · exact hΔV v hv
      · exact hV₂ u hu
      · exact hV₂ v hv
    _ = _ := by dsimp only [N,M]; ring

end ChaplyginBlowup.Ray
