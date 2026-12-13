import ChaplyginBlowup.TransverseForcedHistoryCoercivity
import ChaplyginBlowup.TimeTraceMultiplier

/-! The paper's signed-curvature gap controls the same Gram and skew
multipliers obtained from the parameter-dependent frame traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 13000000 in
theorem transverseHistory_traceCoercivity
    {T C Kf L : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*(T/Real.pi)^2)
    (M : Trace T (E →L[ℝ] F) →L[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T F))
    (hM : ∀ (B : Trace T (E →L[ℝ] F)) (z : TimeL2 T E),
      (M B z : ℝ → F) =ᵐ[timeMeasure T] fun t => (traceExtension hT.le B t) (z t))
    (Q Q₁ : Trace T (E →L[ℝ] F)) (A H : Trace T (F →L[ℝ] F))
    (hFrame : ∀ t : Icc (0:ℝ) T, Q₁ t = (A t).comp (Q t))
    (hQ : ∀ t ∈ Ioo 0 T, HasDerivAt (traceExtension hT.le Q) (traceExtension hT.le Q₁ t) t)
    (hQ₁ : ∀ t ∈ Ioo 0 T, HasDerivAt (traceExtension hT.le Q₁)
      (-((traceExtension hT.le H t).comp (traceExtension hT.le Q t))) t)
    (hA : ∀ t : Icc (0:ℝ) T, ‖A t‖ ≤ L)
    (hH : ∀ (t : Icc (0:ℝ) T) z, ⟪H t z,z⟫ ≤ C*‖z‖^2)
    (hFiber : ∀ (t : Icc (0:ℝ) T) z, ‖z‖ ≤ Kf*‖Q t z‖) :
    let U := M Q
    let U₁ := M Q₁
    let G := U.adjoint.comp U
    let J := U.adjoint.comp U₁-U₁.adjoint.comp U
    ∀ y : TimeL2 T E, totalTimeIntegral hT.le y = 0 →
      ((1-C*(T/Real.pi)^2)/(Kf^2*(1+(T/Real.pi)*L)^2))*‖y‖^2 ≤
        ⟪transverseHistoryOperator hT.le G J y,y⟫ := by
  intro U U₁ G J
  let q := traceExtension hT.le Q
  let q₁ := traceExtension hT.le Q₁
  let a := traceExtension hT.le A
  let h := traceExtension hT.le H
  let q₂ (t : ℝ) := -((h t).comp (q t))
  have hqc : Continuous q := Q.continuous.comp continuous_projIcc
  have hqc₁ : Continuous q₁ := Q₁.continuous.comp continuous_projIcc
  have hhc : Continuous h := H.continuous.comp continuous_projIcc
  have hqc₂ : Continuous q₂ := (hhc.clm_comp hqc).neg
  obtain ⟨L₀,_,hL₀⟩ := exists_timeTraceMultiplier (E := F) (F := F) hT.le
  let AL := L₀ A
  let HL := L₀ H
  let U₂ := -(HL.comp U)
  have hU₁ : U₁ = AL.comp U := by
    apply ContinuousLinearMap.ext
    intro y
    apply Lp.ext
    filter_upwards [hM Q₁ y,hL₀ A (U y),hM Q y] with t h₁ h₂ h₃
    change U₁ y t = AL (U y) t
    rw [h₁,h₂,h₃]
    exact congrArg (fun B : E →L[ℝ] F => B (y t)) (hFrame (projIcc 0 T hT.le t))
  have hU₂ (y : TimeL2 T E) : (U₂ y : ℝ → F) =ᵐ[timeMeasure T] fun t => q₂ t (y t) := by
    filter_upwards [Lp.coeFn_neg (HL (U y)),hL₀ H (U y),hM Q y] with t h₁ h₂ h₃
    change (-HL (U y) : TimeL2 T F) t = _
    rw [h₁]
    change -(HL (U y) t) = _
    change HL (U y) t = h t (U y t) at h₂
    change U y t = q t (y t) at h₃
    rw [h₂,h₃]
    simp only [q₂,neg_apply,comp_apply]
  have hAL : ‖AL‖ ≤ L :=
    AL.opNorm_le_bound hL fun y => timeOperator_norm_le a
      (fun t _ => hA (projIcc 0 T hT.le t)) y (AL y) (hL₀ A y)
  have hHL (y : TimeL2 T F) : ⟪HL y,y⟫ ≤ C*‖y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _)
      ((L2.integrable_inner (𝕜 := ℝ) y y).const_mul C)
    filter_upwards [hL₀ H y] with t ht
    rw [ht,real_inner_self_eq_norm_sq]
    exact hH (projIcc 0 T hT.le t) (y t)
  have hLow (y : TimeL2 T E) : ‖y‖ ≤ Kf*‖U y‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hM Q y] with t ht
    rw [ht]
    exact hFiber (projIcc 0 T hT.le t) (y t)
  exact transverseHistoryOperator_coercive_of_frame hT hC hKf hL hGap q q₁ q₂
    hqc.continuousOn hqc₁.continuousOn hqc₂.continuousOn hQ hQ₁
    U U₁ U₂ (hM Q) (hM Q₁) hU₂ AL HL hU₁ rfl hAL hHL hLow

end ChaplyginBlowup.Ray
