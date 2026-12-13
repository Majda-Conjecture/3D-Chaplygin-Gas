import ChaplyginBlowup.TransverseForcedHistoryProjection
import ChaplyginBlowup.ProfileAngularPrimitive

/-! The same coercive projected history solve is a bounded linear
operator when the prescribed mean displacement vanishes. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Angle

set_option maxHeartbeats 10500000 in
theorem exists_transverseForcedHistory_linear_of_projectedCoercivity
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (gram skew : TimeL2 T E →L[ℝ] TimeL2 T E)
    (hCo : ∀ u : TimeL2 T E, totalTimeIntegral hT.le u = 0 →
      κ*‖u‖^2 ≤ ⟪transverseHistoryOperator hT.le gram skew u,u⟫) :
    let A := transverseHistoryOperator hT.le gram skew
    let I := timeBackwardIntegral (E := E) hT.le
    let P := timeMeanZeroProjection (E := E) hT.le
    ∃ L : TimeL2 T E →L[ℝ] TimeL2 T E,
      ‖L‖ ≤ ‖P‖*‖I‖/κ ∧
      (∀ F : TimeL2 T E, totalTimeIntegral hT.le (L F) = 0 ∧
        ∃ C : E, A (L F)+I F = timeConstant T C) ∧
      ∀ (period : ℝ) (F : ℝ → TimeL2 T E), Continuous F → averageOf period F = 0 →
        averageOf period (fun θ => L (F θ)) = 0 := by
  classical
  intro A I P
  let data (F : TimeL2 T E) := exists_transverseForcedHistory_of_projectedCoercivity
    hT hκ gram skew F (0:E) hCo
  choose W C hMean hEq hBound hUnique using data
  have hMean₀ (F : TimeL2 T E) : totalTimeIntegral hT.le (W F) = 0 := by
    simpa only [smul_zero] using hMean F
  have he (F : TimeL2 T E) : A (W F)+I F = timeConstant T (C F) := hEq F
  let L₀ : TimeL2 T E →ₗ[ℝ] TimeL2 T E :=
    { toFun := W
      map_add' := by
        intro F G
        symm
        apply hUnique (F+G) (W F+W G) (C F+C G)
        · rw [map_add,hMean₀,hMean₀,add_zero,smul_zero]
        · change A (W F+W G)+I (F+G) = _
          rw [map_add,map_add,map_add]
          calc
            _ = (A (W F)+I F)+(A (W G)+I G) := by abel
            _ = _ := by rw [he F,he G]
      map_smul' := by
        intro r F
        symm
        apply hUnique (r • F) (r • W F) (r • C F)
        · rw [map_smul,hMean₀,smul_zero,smul_zero]
        · change A (r • W F)+I (r • F) = _
          rw [map_smul,map_smul,← smul_add,he F,map_smul] }
  let D := ‖P‖*‖I‖/κ
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hL₀ (F : TimeL2 T E) : ‖L₀ F‖ ≤ D*‖F‖ := by
    have hBound₀ : κ*‖W F‖ ≤ ‖P (I F)‖ := by
      have h := hBound F
      change κ*‖W F-timeConstant T (0:E)‖ ≤ ‖P (I F+A (timeConstant T (0:E)))‖ at h
      simpa only [map_zero,sub_zero,add_zero] using h
    have hScale : κ*‖W F‖ ≤ (‖P‖*‖I‖)*‖F‖ := calc
      _ ≤ ‖P (I F)‖ := hBound₀
      _ ≤ ‖P‖*‖I F‖ := P.le_opNorm _
      _ ≤ ‖P‖*(‖I‖*‖F‖) := mul_le_mul_of_nonneg_left (I.le_opNorm F) P.opNorm_nonneg
      _ = _ := by ring
    change ‖W F‖ ≤ (‖P‖*‖I‖/κ)*‖F‖
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hκ).mpr (by rwa [mul_comm ‖W F‖ κ])
  let L := L₀.mkContinuous D hL₀
  refine ⟨L,LinearMap.mkContinuous_norm_le _ hD _,fun F => ⟨hMean₀ F,C F,he F⟩,?_⟩
  intro period F hF hAvg
  unfold averageOf at hAvg ⊢
  rw [L.intervalIntegral_comp_comm (hF.intervalIntegrable 0 period),← map_smul,hAvg,map_zero]

end ChaplyginBlowup.Ray
