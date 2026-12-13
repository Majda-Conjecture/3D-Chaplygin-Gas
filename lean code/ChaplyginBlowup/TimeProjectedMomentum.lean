import ChaplyginBlowup.SlabOperatorCalculus
import ChaplyginBlowup.TimeDualWeakDerivative
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The weak projected momentum on the fixed label subspace. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {T : ℝ}

/-- The adjoint of a true Bochner multiplier is the pointwise adjoint. -/
theorem timeOperator_action_adjoint_ae (U : ℝ → E →L[ℝ] F) (hU : ContinuousOn U (Icc 0 T))
    (M : TimeL2 T E →L[ℝ] TimeL2 T F)
    (hM : ∀ u : TimeL2 T E, (M u : ℝ → F) =ᵐ[timeMeasure T] fun t => U t (u t))
    (v : TimeL2 T F) :
    (M.adjoint v : ℝ → E) =ᵐ[timeMeasure T] fun t => (U t).adjoint (v t) := by
  have hUc : ContinuousOn (fun t => (U t).adjoint) (Icc 0 T) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hU
  obtain ⟨N, hN⟩ := exists_timeOperator_action (fun t => (U t).adjoint) hUc
  have hEq : M.adjoint v = N v := by
    apply ext_inner_right ℝ
    intro u
    rw [adjoint_inner_left, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hM u, hN v] with t ht hs
    rw [hs, ht, adjoint_inner_left]
  rw [hEq]
  exact hN v

/-- The weak two-source test identity in the moving image gives the time
graph of the projected momentum on its fixed Hilbert domain. -/
theorem projectedMomentum_mem_H1 (hT : 0 < T) (M : TimeL2 T E →L[ℝ] TimeL2 T F)
    (p g : TimeL2 T F)
    (hWeak : ∀ w : Graph T E, w ∈ H10 (E := E) T → ⟪p, M w.snd⟫ + ⟪g, M w.fst⟫ = 0) :
    WithLp.toLp 2 (M.adjoint p, M.adjoint g) ∈ H1 (E := E) T := by
  apply mem_H1_of_dual_zero_endpoint_test hT
  intro w hw
  simpa only [adjoint_inner_left] using hWeak w hw

end ChaplyginBlowup.TimeSobolev
