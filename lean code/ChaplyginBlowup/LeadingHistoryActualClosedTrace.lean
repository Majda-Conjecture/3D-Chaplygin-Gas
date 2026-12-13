import ChaplyginBlowup.LeadingHistorySmoothProjectionOfEquation
import ChaplyginBlowup.TransverseHistoryNormalizedTraceData
import ChaplyginBlowup.TransverseHistoryProjectionOfNormalizedRate
import ChaplyginBlowup.TransverseHistoryTraceCoefficients
import ChaplyginBlowup.TransverseHistorySmoothReadout
import ChaplyginBlowup.AcousticJacobiTraceSum

/-! Recover label regularity on the original closed history trace from
its homogeneous normalized equation and its fixed terminal coordinate. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 22500000 in
theorem leadingHistory_contDiffOn_actualClosedTrace
    {T κ Kf : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hKf : 0 < Kf) {O : Set D} (hO : IsOpen O)
    (M : Trace T (E →L[ℝ] F) →L[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T F))
    (hM : ∀ (B : Trace T (E →L[ℝ] F)) (z : TimeL2 T E),
      (M B z : ℝ → F) =ᵐ[timeMeasure T] fun t => (traceExtension hT.le B t) (z t))
    (Q Q₁ : D → Trace T (E →L[ℝ] F)) (W : D → Trace T E) (ξT : E)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O)
    (hD : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT.le (Q x)) (Q₁ x t) (Icc 0 T) (t:ℝ))
    (hFiber : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) z, ‖z‖ ≤ Kf*‖Q x t z‖)
    (hMean : ∀ x ∈ O, totalTimeIntegral hT.le (traceToLp hT.le (W x)) = ξT)
    (hRate : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T,
      let P := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
      HasDerivWithinAt (traceExtension hT.le (W x))
        (-(2:ℝ) • P (Q₁ x t (W x t))) (Icc 0 T) (t:ℝ)) :
    let G (x : D) := (M (Q x)).adjoint.comp (M (Q x))
    let J (x : D) := (M (Q x)).adjoint.comp (M (Q₁ x))-(M (Q₁ x)).adjoint.comp (M (Q x))
    (∀ x ∈ O, ∀ z : TimeL2 T E, totalTimeIntegral hT.le z = 0 →
      κ*‖z‖^2 ≤ ⟪transverseHistoryOperator hT.le (G x) (J x) z,z⟫) →
    ContDiffOn ℝ ∞ W O := by
  intro G J hCo
  let w := fun x => traceToLp hT.le (W x)
  let f : D → Trace T F := fun _ => 0
  let g : D → Trace T E := fun _ => 0
  let gL : D → TimeL2 T E := fun _ => 0
  obtain ⟨hG,hJ,_,hCoeffs⟩ :=
    transverseHistory_traceCoefficients hT.le M hM Q Q₁ f hQ hQ₁ contDiffOn_const
  obtain ⟨B,_,_,_,hB⟩ :=
    exists_transverseHistory_normalizedTraceData hKf Q Q₁ f hQ hQ₁ contDiffOn_const hFiber
  obtain ⟨P,hP,hGram⟩ := exists_transverseHistory_gramTrace Q hQ
  have hUnit (x : D) (hx : x ∈ O) (t : Icc (0:ℝ) T) : IsUnit (P x t) := by
    rw [hGram]
    apply gramOperator_isUnit (Q x t) (inv_pos.mpr hKf)
    intro z
    rw [inv_mul_le_iff₀ hKf]
    exact hFiber x hx t z
  have hEq (x : D) (hx : x ∈ O) :
      ∃ c : E, transverseHistoryOperator hT.le (G x) (J x) (w x) = timeConstant T c := by
    have hNorm := transverseHistory_projectedEquation_of_normalizedRate hT.le (Q x) (Q₁ x)
      (B x) (g x) (W x) (G x) (J x) (hCoeffs x).1 (hCoeffs x).2.1
      (fun t => by rw [← hGram x t]; exact hUnit x hx t) (hD x hx)
      (fun t => ((hB x hx).2.2 t).1) (fun t => by
        rw [((hB x hx).2.2 t).1]
        simpa only [g,ContinuousMap.zero_apply,add_zero,smul_apply,comp_apply] using hRate x hx t)
    simpa only [g,map_zero,add_zero,w] using hNorm
  have hSmooth := leadingHistory_smoothProjection_of_equation hT hκ hO G J hG hJ ξT w hCo
    (fun x hx => ⟨hMean x hx,hEq x hx⟩)
  let BInv (x : D) := Ring.inverse (P x)
  have hInv : ContDiffOn ℝ ∞ BInv O := timeTrace_ringInverse_contDiffOn P hP hUnit
  have hInvMul (x : D) (hx : x ∈ O) (t : Icc (0:ℝ) T) (z : E) : BInv x t (P x t z) = z := by
    change (Ring.inverse (P x)) t (P x t z) = z
    rw [(timeTrace_isUnit_and_inverse_apply (P x) (hUnit x hx)).2 t]
    exact congrArg (fun A : E →L[ℝ] E => A z) (Ring.inverse_mul_cancel _ (hUnit x hx t))
  have hMulInv (x : D) (hx : x ∈ O) (t : Icc (0:ℝ) T) (z : E) : P x t (BInv x t z) = z := by
    change P x t ((Ring.inverse (P x)) t z) = z
    rw [(timeTrace_isUnit_and_inverse_apply (P x) (hUnit x hx)).2 t]
    exact congrArg (fun A : E →L[ℝ] E => A z) (Ring.mul_inverse_cancel _ (hUnit x hx t))
  have hGramAe (x : D) (_hx : x ∈ O) : (G x (w x) : ℝ → E) =ᵐ[timeMeasure T]
      fun t => (traceExtension hT.le (P x) t) (w x t) := by
    filter_upwards [(hCoeffs x).1 (w x)] with t ht
    change G x (w x) t = P x (projIcc 0 T hT.le t) (w x t)
    rw [hGram]
    exact ht
  obtain ⟨Z,hZ,hRead⟩ := exists_transverseHistory_smoothReadout hT G J gL w P BInv
    hG hJ contDiffOn_const hSmooth.1 hInv hInvMul hMulInv hGramAe
    (fun x hx => by simpa only [gL,map_zero,add_zero] using hEq x hx)
  exact hZ.congr (fun x hx => traceToLp_injective_of_pos hT (hRead x hx).1.symm)

end ChaplyginBlowup.Ray
