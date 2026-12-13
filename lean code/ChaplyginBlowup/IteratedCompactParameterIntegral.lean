import ChaplyginBlowup.OpenAIGeometry.CompactParameterIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Joint smoothness of the spatial derivatives in a compact-parameter
integral, and the exact formula for the derivative of the integral. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace EulerCompactParameterIntegral

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem iteratedFDeriv_intervalIntegral_eq_and_joint_smooth
    (n : ℕ) {a b : ℝ} (hab : a ≤ b) (F : X × ℝ → E) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : X × ℝ => iteratedFDeriv ℝ n (fun x => F (x,z.2)) z.1) ∧
    ∀ x : X, iteratedFDeriv ℝ n (fun y => ∫ t in a..b, F (y,t)) x =
      ∫ t in a..b, iteratedFDeriv ℝ n (fun y => F (y,t)) x := by
  induction n with
  | zero =>
    let C := (continuousMultilinearCurryFin0 ℝ X E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have read (z : X × ℝ) : iteratedFDeriv ℝ 0 (fun x => F (x,z.2)) z.1 = C (F z) := rfl
    refine ⟨?_,?_⟩
    · simp only [read]
      exact C.contDiff.comp hF
    · intro x
      have hInt : IntervalIntegrable (fun t : ℝ => F (x,t)) volume a b :=
        (hF.continuous.comp (continuous_const.prodMk continuous_id :
          Continuous (fun t : ℝ => (x,t)))).intervalIntegrable a b
      change C (∫ t in a..b, F (x,t)) = ∫ t in a..b, C (F (x,t))
      exact (C.intervalIntegral_comp_comm hInt).symm
  | succ n ih =>
    obtain ⟨smooth,integrate⟩ := ih
    let G (z : X × ℝ) := iteratedFDeriv ℝ n (fun x => F (x,z.2)) z.1
    let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => X) E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have slice (z : X × ℝ) : fderiv ℝ (fun x => G (x,z.2)) z.1 = parameterDerivative G z := by
      have hIn : HasFDerivAt (fun x : X => (x,z.2)) (inl ℝ X ℝ) z.1 :=
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
      exact ((smooth.differentiable (by simp) z).hasFDerivAt.comp z.1 hIn).fderiv
    have read (z : X × ℝ) : iteratedFDeriv ℝ (n+1) (fun x => F (x,z.2)) z.1 = C (parameterDerivative G z) := by
      rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
      change C (fderiv ℝ (fun x => G (x,z.2)) z.1) = _
      rw [slice]
    have sDG : ContDiff ℝ ∞ (parameterDerivative G) := parameterDerivative_contDiff G smooth
    refine ⟨?_,?_⟩
    · simp only [read]
      exact C.contDiff.comp sDG
    · intro x
      rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
      have readLower : iteratedFDeriv ℝ n (fun y => ∫ t in a..b, F (y,t)) =
          fun y => ∫ t in a..b, G (y,t) := funext integrate
      rw [readLower,(integral_hasFDerivAt a b hab G smooth x).fderiv]
      change C (∫ t in a..b, parameterDerivative G (x,t)) = _
      have hInt : IntervalIntegrable (fun t : ℝ => parameterDerivative G (x,t)) volume a b :=
        (sDG.continuous.comp (continuous_const.prodMk continuous_id :
          Continuous (fun t : ℝ => (x,t)))).intervalIntegrable a b
      rw [← C.intervalIntegral_comp_comm hInt]
      exact intervalIntegral.integral_congr (fun t _ => (read (x,t)).symm)

end EulerCompactParameterIntegral
