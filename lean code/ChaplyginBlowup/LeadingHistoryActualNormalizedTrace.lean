import ChaplyginBlowup.LeadingHistoryCoordinatesRate
import ChaplyginBlowup.TimeZeroEndpoint
import ChaplyginBlowup.TimeTraceMultiplier

/-! Continuous coordinates of the already constructed physical ray on
the closed history window, with the same H¹ displacement and endpoint. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 14500000 in
theorem exists_leadingHistory_actualNormalizedTrace
    {T Kf : ℝ} (hT : 0 < T) (hKf : 0 < Kf)
    (Q Q₁ : Trace T (E →L[ℝ] Space))
    (M : ℝ → Space →L[ℝ] Space) (m u : ℝ → Space) (R : ℝ → Space →L[ℝ] E)
    (z : H1 (E := E) T) (ξT : E)
    (hz₀ : trace hT z (leftEndpoint hT.le) = 0)
    (hzT : trace hT z (rightEndpoint hT.le) = ξT)
    (hFrame : ∀ t : Icc (0:ℝ) T, Q₁ t = (M t).comp (Q t))
    (hLow : ∀ (t : Icc (0:ℝ) T) y, ‖y‖ ≤ Kf*‖Q t y‖)
    (hLeft : ∀ (t : Icc (0:ℝ) T) y, R t (Q t y) = y)
    (hm : ∀ t ∈ Icc 0 T, m t ≠ 0) (hTan : ∀ t ∈ Icc 0 T, ⟪m t,u t⟫ = 0)
    (hRange : ∀ t : Icc (0:ℝ) T, Set.range (Q t) = {x : Space | ⟪m t,x⟫ = 0})
    (hR : ∀ t ∈ Icc 0 T, HasDerivWithinAt R (-(R t).comp (M t)) (Icc 0 T) t)
    (hu : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (amplitudeRhs (M t) (m t) (u t)) (Icc 0 T) t)
    (hAmp : ∀ᵐ t ∂timeMeasure T,
      traceExtension hT.le Q t ((z : Graph T E).snd t) = u t) :
    ∃ W : Trace T E, traceToLp hT.le W = (z : Graph T E).snd ∧
      totalTimeIntegral hT.le (traceToLp hT.le W) = ξT ∧
      ∀ t : Icc (0:ℝ) T,
        Q t (W t) = u t ∧
        let P := (Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint
        HasDerivWithinAt (traceExtension hT.le W)
          (-(2:ℝ) • P (Q₁ t (W t))) (Icc 0 T) (t:ℝ) := by
  let f (t : ℝ) := R t (u t)
  have hRc : ContinuousOn R (Icc 0 T) := fun t ht => (hR t ht).continuousWithinAt
  have huc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
  let W : Trace T E := ⟨fun t => f t,(hRc.clm_apply huc).domRestrict⟩
  have hW (t : ℝ) (ht : t ∈ Icc 0 T) : traceExtension hT.le W t = f t := by
    change f (projIcc 0 T hT.le t) = f t
    rw [projIcc_of_mem hT.le ht]
  have hL : traceToLp hT.le W = (z : Graph T E).snd := by
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le W,hAmp,ae_restrict_mem measurableSet_Ioc]
      with t ht hA hI
    have hI' : t ∈ Icc 0 T := Ioc_subset_Icc_self hI
    rw [ht,hW t hI']
    change Q (projIcc 0 T hT.le t) ((z : Graph T E).snd t) = u t at hA
    rw [projIcc_of_mem hT.le hI'] at hA
    change R t (u t) = (z : Graph T E).snd t
    rw [← hA]
    exact hLeft ⟨t,hI'⟩ _
  have hMean : totalTimeIntegral hT.le (traceToLp hT.le W) = ξT := by
    have he := trace_sub_eq_integral hT z (leftEndpoint hT.le) (rightEndpoint hT.le) hT.le
    rw [hz₀,hzT,sub_zero] at he
    exact (congrArg (totalTimeIntegral hT.le) hL).trans
      ((totalTimeIntegral_apply hT.le _).trans he.symm)
  refine ⟨W,hL,hMean,?_⟩
  intro t
  have hReconstruct : Q t (R t (u t)) = u t := by
    have hp : u t ∈ Set.range (Q t) := by
      rw [hRange t]
      exact hTan t t.property
    obtain ⟨y,hy⟩ := hp
    rw [← hy,hLeft]
  have hUnit : IsUnit (gramOperator (Q t)) := by
    apply gramOperator_isUnit (Q t) (inv_pos.mpr hKf)
    intro y
    rw [inv_mul_le_iff₀ hKf]
    exact hLow t y
  refine ⟨hReconstruct,?_⟩
  intro P
  have hDeriv := leadingHistory_coordinates_hasDerivWithinAt (M t) (m t) (hm t t.property)
    (Q t) hUnit (hRange t) R u (hLeft t) hReconstruct (hR t t.property) (hu t t.property)
  change HasDerivWithinAt f (-(2:ℝ) • P (M t (Q t (W t)))) (Icc 0 T) t at hDeriv
  rw [← show Q₁ t (W t) = M t (Q t (W t)) by rw [hFrame]; rfl] at hDeriv
  exact hDeriv.congr hW (hW t t.property)

end ChaplyginBlowup.Ray
