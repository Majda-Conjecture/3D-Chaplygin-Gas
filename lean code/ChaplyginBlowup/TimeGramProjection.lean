import ChaplyginBlowup.TimeGramRecovery
import ChaplyginBlowup.GramVelocityEquation

/-! The real Bochner projection and its exact reflection bound. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Variational

open TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The time-dependent Gram projection is a contraction on the genuine (L²)
space, and its reflection is exactly isometric. -/
theorem exists_timeGramProjection {T : ℝ} (U : ℝ → E →L[ℝ] F) (hU : ContinuousOn U (Icc 0 T))
    (hG : ∀ t ∈ Icc 0 T, IsUnit (gramOperator (U t))) :
    ∃ P : TimeL2 T F →L[ℝ] TimeL2 T F, ‖P‖ ≤ 1 ∧
      (∀ v : TimeL2 T F, ‖v - (2 : ℝ) • P v‖ = ‖v‖) ∧
      ∀ v : TimeL2 T F, (P v : ℝ → F) =ᵐ[timeMeasure T] fun t => gramProjection (U t) (v t) := by
  obtain ⟨P, hP⟩ := exists_timeOperator_action (fun t => gramProjection (U t))
    (gramProjection_continuousOn U hU hG)
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hNorm (v : TimeL2 T F) : ‖P v‖ ≤ ‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hP v, hTime] with t hPt ht
    rw [hPt]
    exact gramProjection_norm_le (U t) (hG t ht) (v t)
  refine ⟨P, P.opNorm_le_bound zero_le_one (fun v => by simpa only [one_mul] using hNorm v), ?_, hP⟩
  intro v
  have hv : ∀ᵐ t ∂timeMeasure T, ‖(v - (2 : ℝ) • P v) t‖ = ‖v t‖ := by
    filter_upwards [hP v, hTime, Lp.coeFn_sub v ((2 : ℝ) • P v), Lp.coeFn_smul (2 : ℝ) (P v)]
      with t hPt ht hs hsm
    change (v - (2 : ℝ) • P v) t = v t - ((2 : ℝ) • P v) t at hs
    change ((2 : ℝ) • P v) t = (2 : ℝ) • P v t at hsm
    rw [hs, hsm, hPt]
    exact gramProjection_reflection_norm (U t) (hG t ht) (v t)
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hv.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hv.mono fun _ h => h.symm.le))

end ChaplyginBlowup.Variational
