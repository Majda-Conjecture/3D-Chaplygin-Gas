import ChaplyginBlowup.TransverseForcedHistoryAction
import ChaplyginBlowup.TimeOperatorTrace

/-! The actual two-endpoint Poincaré constant gives the manuscript's
history margin and its fixed-carrier coercivity bound. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 12000000 in
theorem transverseHistoryOperator_coercive_of_frame
    {T K Kf L : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-K*(T/Real.pi)^2)
    (Q Q₁ Q₂ : ℝ → E →L[ℝ] F)
    (hQ : ContinuousOn Q (Icc 0 T)) (hQ₁ : ContinuousOn Q₁ (Icc 0 T)) (hQ₂ : ContinuousOn Q₂ (Icc 0 T))
    (hQd : ∀ t ∈ Ioo 0 T, HasDerivAt Q (Q₁ t) t)
    (hQ₁d : ∀ t ∈ Ioo 0 T, HasDerivAt Q₁ (Q₂ t) t)
    (U U₁ U₂ : TimeL2 T E →L[ℝ] TimeL2 T F)
    (hU : ∀ y : TimeL2 T E, (U y : ℝ → F) =ᵐ[timeMeasure T] fun t => Q t (y t))
    (hU₁ : ∀ y : TimeL2 T E, (U₁ y : ℝ → F) =ᵐ[timeMeasure T] fun t => Q₁ t (y t))
    (hU₂ : ∀ y : TimeL2 T E, (U₂ y : ℝ → F) =ᵐ[timeMeasure T] fun t => Q₂ t (y t))
    (A H : TimeL2 T F →L[ℝ] TimeL2 T F)
    (hFrame₁ : U₁ = A.comp U) (hFrame₂ : U₂ = -(H.comp U))
    (hA : ‖A‖ ≤ L) (hH : ∀ x : TimeL2 T F, ⟪H x,x⟫ ≤ K*‖x‖^2)
    (hLow : ∀ y : TimeL2 T E, ‖y‖ ≤ Kf*‖U y‖)
    (y : TimeL2 T E) (hy : totalTimeIntegral hT.le y = 0) :
    let G := U.adjoint.comp U
    let J := U.adjoint.comp U₁-U₁.adjoint.comp U
    ((1-K*(T/Real.pi)^2)/(Kf^2*(1+(T/Real.pi)*L)^2))*‖y‖^2 ≤
      ⟪transverseHistoryOperator hT.le G J y,y⟫ := by
  intro G J
  let z := timeForwardIntegral hT.le y
  let ψ : Graph T E := WithLp.toLp 2 (z,y)
  have hψ : ψ ∈ H10 (E := E) T := timeForwardIntegral_mem_H10 hT y hy
  let η : H10 (E := F) T := ⟨timeOperatorProductGraph U U₁ ψ,
    timeOperatorProductGraph_mem_H10 hT Q Q₁ hQ hQ₁ hQd U U₁ hU hU₁ hψ⟩
  let η₁ : H1 (E := F) T := ⟨timeOperatorProductGraph U₁ U₂ ψ,
    timeOperatorProductGraph_mem_H1 hT Q₁ Q₂ hQ₁ hQ₂ hQ₁d U₁ U₂ hU₁ hU₂ (H10_le_H1 T hψ)⟩
  let x := U z
  let d := U y+U₁ z
  have hEta : (η : Graph T F).fst = x ∧ (η : Graph T F).snd = d :=
    ⟨rfl,add_comm _ _⟩
  have hξ₁ : (η₁ : Graph T F).snd = U₁ y-H x := by
    change U₂ z+U₁ y = _
    rw [hFrame₂,neg_apply,comp_apply]
    abel
  obtain ⟨h₀,h₁⟩ := H10_trace_endpoints hT η
  have hParts := H1_inner_time_parts hT (H10InH1 T η) η₁
  change ⟪(η : Graph T F).snd,U₁ z⟫+⟪(η : Graph T F).fst,(η₁ : Graph T F).snd⟫ =
    ⟪trace hT (H10InH1 T η) (rightEndpoint hT.le),trace hT η₁ (rightEndpoint hT.le)⟫-
      ⟪trace hT (H10InH1 T η) (leftEndpoint hT.le),trace hT η₁ (leftEndpoint hT.le)⟫ at hParts
  rw [hEta.1,hEta.2,hξ₁] at hParts
  simp only [h₀,h₁,inner_zero_left,sub_zero] at hParts
  have hAction : ⟪transverseHistoryOperator hT.le G J y,y⟫ = ‖d‖^2-⟪H x,x⟫ :=
    transverseHistoryOperator_quadratic_eq_action hT U U₁ H y hParts
  have hP : ‖x‖ ≤ T/Real.pi*‖d‖ := by
    have h := H10_poincare hT η.property
    rwa [hEta.1,hEta.2] at h
  let a := T/Real.pi
  let r := Kf*(1+a*L)
  let κ := 1-K*a^2
  have ha : 0 ≤ a := div_nonneg hT.le Real.pi_pos.le
  have hr : 0 < r := mul_pos hKf (by linarith only [mul_nonneg ha hL])
  have hPos : 0 ≤ κ := hGap.le
  have hAction' : κ*‖d‖^2 ≤ ‖d‖^2-⟪H x,x⟫ := by
    have hSq : ‖x‖^2 ≤ (a*‖d‖)^2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mpr hP
    have hHH := (hH x).trans (mul_le_mul_of_nonneg_left hSq hK)
    dsimp only [κ]
    rw [mul_pow] at hHH
    nlinarith only [hHH]
  have hUy : U y = d-A x := by
    have he : U₁ z = A x := congrArg (fun L : TimeL2 T E →L[ℝ] TimeL2 T F => L z) hFrame₁
    simp only [d,← he,add_sub_cancel_right]
  have hNorm : ‖y‖ ≤ r*‖d‖ := calc
    _ ≤ Kf*‖U y‖ := hLow y
    _ ≤ Kf*(‖d‖+‖A x‖) := by rw [hUy]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hKf.le
    _ ≤ Kf*(‖d‖+L*(a*‖d‖)) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((A.le_of_opNorm_le hA x).trans (mul_le_mul_of_nonneg_left hP hL))) hKf.le
    _ = _ := by dsimp only [r]; ring
  have hSquare : ‖y‖^2 ≤ r^2*‖d‖^2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr.le (norm_nonneg _))).mpr hNorm
  have hDiv : (κ/r^2)*‖y‖^2 ≤ κ*‖d‖^2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    calc
      _ ≤ κ*(r^2*‖d‖^2) := mul_le_mul_of_nonneg_left hSquare hPos
      _ = _ := by ring
  rw [hAction]
  have he : Kf^2*(1+a*L)^2 = r^2 := by simp only [r,mul_pow]
  change (κ/(Kf^2*(1+a*L)^2))*‖y‖^2 ≤ _
  rw [he]
  exact hDiv.trans hAction'

end ChaplyginBlowup.Ray
