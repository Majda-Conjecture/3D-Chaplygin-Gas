import ChaplyginBlowup.LeadingHistoryProjectionCoercivity
import ChaplyginBlowup.RayHistoryH1Form
import ChaplyginBlowup.TimeTraceMultiplier

/-! The physical history action supplies coercivity of the actual
Gram and skew multipliers in the transported leading frame. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 13000000 in
theorem leadingHistory_traceCoercivity_of_physicalAction
    {T Kf L : ℝ} (hT : 0 < T) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (M : Trace T (E →L[ℝ] Space) →L[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T Space))
    (hM : ∀ (B : Trace T (E →L[ℝ] Space)) (z : TimeL2 T E),
      (M B z : ℝ → Space) =ᵐ[timeMeasure T] fun t => (traceExtension hT.le B t) (z t))
    (Q Q₁ : Trace T (E →L[ℝ] Space)) (A H : Trace T (Space →L[ℝ] Space))
    (hFrame : ∀ t : Icc (0:ℝ) T, Q₁ t = (A t).comp (Q t))
    (hQ : ∀ t ∈ Ioo 0 T, HasDerivAt (traceExtension hT.le Q) (traceExtension hT.le Q₁ t) t)
    (hQ₁ : ∀ t ∈ Ioo 0 T, HasDerivAt (traceExtension hT.le Q₁)
      (-((traceExtension hT.le H t).comp (traceExtension hT.le Q t))) t)
    (hA : ∀ t : Icc (0:ℝ) T, ‖A t‖ ≤ L)
    (hFiber : ∀ (t : Icc (0:ℝ) T) z, ‖z‖ ≤ Kf*‖Q t z‖)
    (hPhysical : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤
        historyForm hT (H := traceExtension hT.le H)
          ((H.continuous.comp (continuous_projIcc (h := hT.le))).continuousOn) w w) :
    let U := M Q
    let U₁ := M Q₁
    let G := U.adjoint.comp U
    let J := U.adjoint.comp U₁-U₁.adjoint.comp U
    ∀ y : TimeL2 T E, totalTimeIntegral hT.le y = 0 →
      ((1/2:ℝ)/(Kf^2*(1+T*L)^2))*‖y‖^2 ≤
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
  obtain ⟨L₀,_,hL₀⟩ := exists_timeTraceMultiplier (E := Space) (F := Space) hT.le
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
    exact congrArg (fun B : E →L[ℝ] Space => B (y t)) (hFrame (projIcc 0 T hT.le t))
  have hU₂ (y : TimeL2 T E) : (U₂ y : ℝ → Space) =ᵐ[timeMeasure T] fun t => q₂ t (y t) := by
    filter_upwards [Lp.coeFn_neg (HL (U y)),hL₀ H (U y),hM Q y] with t h₁ h₂ h₃
    change (-HL (U y) : TimeL2 T Space) t = _
    rw [h₁]
    change -(HL (U y) t) = _
    change HL (U y) t = h t (U y t) at h₂
    change U y t = q t (y t) at h₃
    rw [h₂,h₃]
    simp only [q₂,neg_apply,comp_apply]
  have hAL : ‖AL‖ ≤ L :=
    AL.opNorm_le_bound hL fun y => timeOperator_norm_le a
      (fun t _ => hA (projIcc 0 T hT.le t)) y (AL y) (hL₀ A y)
  have hAction (w : H10 (E := Space) T) : (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤
      ‖(w : Graph T Space).snd‖^2-⟪HL (w : Graph T Space).fst,(w : Graph T Space).fst⟫ := by
    let u := H10InH1 T w
    have hPot : HL (w : Graph T Space).fst = historyPotential hT hhc.continuousOn u := by
      apply Lp.ext
      filter_upwards [hL₀ H (w : Graph T Space).fst,
        historyPotential_ae hT hhc.continuousOn u,trace_ae_eq hT u] with t h₁ h₂ h₃
      change (w : Graph T Space).fst t = traceExtension hT.le (trace hT u) t at h₃
      rw [h₁,h₂,h₃]
    have hp := hPhysical u (H10_trace_endpoints hT w).1
    change (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤
      ⟪(w : Graph T Space).snd,(w : Graph T Space).snd⟫-
        ⟪historyPotential hT hhc.continuousOn u,(w : Graph T Space).fst⟫ at hp
    rw [real_inner_self_eq_norm_sq] at hp
    rw [hPot]
    exact hp
  have hLow (y : TimeL2 T E) : ‖y‖ ≤ Kf*‖U y‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hM Q y] with t ht
    rw [ht]
    exact hFiber (projIcc 0 T hT.le t) (y t)
  exact leadingHistoryOperator_coercive_of_physicalAction hT hKf hL q q₁ q₂
    hqc.continuousOn hqc₁.continuousOn hqc₂.continuousOn hQ hQ₁
    U U₁ U₂ (hM Q) (hM Q₁) hU₂ AL HL hU₁ rfl hAL hAction hLow

end ChaplyginBlowup.Ray
