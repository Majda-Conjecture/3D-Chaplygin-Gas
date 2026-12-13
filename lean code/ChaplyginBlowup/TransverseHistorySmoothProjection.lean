import ChaplyginBlowup.TransverseHistoryParameterEquation
import ChaplyginBlowup.FixedProjectionParameterSmooth

/-! All parameter orders belong to the same zero-displacement history
in the fixed time Hilbert space. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 12500000 in
theorem exists_transverseHistory_smoothProjection
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {O : Set D} (hO : IsOpen O)
    (G J : D → TimeL2 T E →L[ℝ] TimeL2 T E) (f : D → TimeL2 T E)
    (hG : ContDiffOn ℝ ∞ G O) (hJ : ContDiffOn ℝ ∞ J O) (hf : ContDiffOn ℝ ∞ f O)
    (hCo : ∀ x ∈ O, ∀ u : TimeL2 T E, totalTimeIntegral hT.le u = 0 →
      κ*‖u‖^2 ≤ ⟪transverseHistoryOperator hT.le (G x) (J x) u,u⟫) :
    let A (x : D) := transverseHistoryOperator hT.le (G x) (J x)
    let I := timeBackwardIntegral (E := E) hT.le
    let tot := totalTimeIntegral (E := E) hT.le
    ∃ w : D → TimeL2 T E,
      ContDiffOn ℝ ∞ w O ∧
      (∀ x ∈ O, tot (w x) = 0 ∧ ∃ c : E, A x (w x)+I (f x) = timeConstant T c) ∧
      ∀ x ∈ O, ∀ v : D,
        tot (fderiv ℝ w x v) = 0 ∧
        κ*‖fderiv ℝ w x v‖ ≤ ‖(timeMeanZeroProjection hT.le)
          (((fderiv ℝ A x) v) (w x)+I (fderiv ℝ f x v))‖ ∧
        ∃ c : E, A x (fderiv ℝ w x v)+((fderiv ℝ A x) v) (w x)+
          I (fderiv ℝ f x v) = timeConstant T c := by
  intro A I tot
  obtain ⟨w,hW,_,hDw⟩ := exists_transverseHistory_parameterEquation hT hκ hO G J f
    (hG.differentiableOn (by simp)) (hJ.differentiableOn (by simp))
    (hf.differentiableOn (by simp)) hCo
  let V := tot.ker
  let g (x : D) := -(I (f x))
  let P := timeMeanZeroProjection (E := E) hT.le
  let op : (TimeL2 T E →L[ℝ] TimeL2 T E) →L[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T E) :=
    (compL ℝ (TimeL2 T E) (TimeL2 T E) (TimeL2 T E)) I
  have hOp := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := TimeL2 T E →L[ℝ] TimeL2 T E) (F := TimeL2 T E →L[ℝ] TimeL2 T E) op
  have hA : ContDiffOn ℝ ∞ A O := by
    change ContDiffOn ℝ ∞ (G - ((fun R : TimeL2 T E →L[ℝ] TimeL2 T E => op R) ∘ J)) O
    exact hG.sub (hOp.comp_contDiffOn hJ)
  have hI := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := TimeL2 T E) (F := TimeL2 T E) I
  have hg : ContDiffOn ℝ ∞ g O := (hI.comp_contDiffOn hf).neg
  have hCV (x : D) (hx : x ∈ O) (u : TimeL2 T E) (hu : u ∈ V) :
      κ*‖u‖^2 ≤ ⟪A x u,u⟫ := hCo x hx u (LinearMap.mem_ker.mp hu)
  have hPV : P = V.starProjection := timeMeanZeroProjection_eq_starProjection hT
  have hWV (x : D) (hx : x ∈ O) : w x ∈ V ∧
      V.starProjection (A x (w x)) = V.starProjection (g x) := by
    obtain ⟨hm,c,hc⟩ := hW x hx
    have hc₀ : P (timeConstant T c) = 0 := by
      change timeConstant T c-timeConstant T (T⁻¹ • tot (timeConstant T c)) = 0
      rw [totalTimeIntegral_timeConstant,smul_smul,inv_mul_cancel₀ hT.ne',one_smul,sub_self]
    have he : P (A x (w x))+P (I (f x)) = 0 := by rw [← map_add,hc,hc₀]
    refine ⟨LinearMap.mem_ker.mpr hm,?_⟩
    change V.starProjection (A x (w x)) = V.starProjection (-(I (f x)))
    rw [← hPV,map_neg]
    exact add_eq_zero_iff_eq_neg.mp he
  exact ⟨w,fixedProjection_contDiffOn_of_equation V hκ A g w hA hg hCV hWV,hW,hDw⟩

end ChaplyginBlowup.Ray
