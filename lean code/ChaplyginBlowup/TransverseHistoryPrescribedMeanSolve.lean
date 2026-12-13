import ChaplyginBlowup.TransverseHistorySmoothFromFrameTraces
import ChaplyginBlowup.TransverseHistoryRateOfSmoothReadout
import ChaplyginBlowup.TransverseHistoryNormalizedTraceData
import ChaplyginBlowup.TimeMeanZeroPrimitive

/-! Construct the prescribed-mean history by solving the projected
zero-mean equation for `w - w_*`. The original frame and its Gram matrix
are used throughout. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 17000000 in
theorem exists_transverseHistory_prescribedMean_of_frameTraces
    {T C Kf L : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*(T/Real.pi)^2) {O : Set D} (hO : IsOpen O)
    (Q Q₁ : D → Trace T (E →L[ℝ] F)) (V H : D → Trace T (F →L[ℝ] F))
    (f : D → Trace T F) (a : D → E)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O)
    (hf : ContDiffOn ℝ ∞ f O) (ha : ContDiffOn ℝ ∞ a O)
    (hFrame : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, Q₁ x t = (V x t).comp (Q x t))
    (hD : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT.le (Q x)) (Q₁ x t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ x ∈ O, ∀ t ∈ Ioo 0 T,
      HasDerivAt (traceExtension hT.le (Q₁ x))
        (-((traceExtension hT.le (H x) t).comp (traceExtension hT.le (Q x) t))) t)
    (hV : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, ‖V x t‖ ≤ L)
    (hH : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) z, ⟪H x t z,z⟫ ≤ C*‖z‖^2)
    (hFiber : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) z, ‖z‖ ≤ Kf*‖Q x t z‖) :
    ∃ W : D → Trace T E, ContDiffOn ℝ ∞ W O ∧ ∀ x ∈ O,
      totalTimeIntegral hT.le (traceToLp hT.le (W x)) = T • a x ∧
      ∀ t : Icc (0:ℝ) T, let P := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
        HasDerivWithinAt (traceExtension hT.le (W x))
          (-(2:ℝ) • P (Q₁ x t (W x t)) + P (f x t)) (Icc 0 T) (t:ℝ) := by
  let A : E →L[ℝ] Trace T E := ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)
  let aConst (x : D) := A (a x)
  have haConst : ContDiffOn ℝ ∞ aConst O := A.contDiff.comp_contDiffOn ha
  let fShift (x : D) := f x - (2:ℝ) • traceClmApply T (Q₁ x) (aConst x)
  have hfShift : ContDiffOn ℝ ∞ fShift O := hf.sub ((contDiffOn_traceClmApply hQ₁ haConst).const_smul _)
  have hInner (x : D) (hx : x ∈ O) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (traceExtension hT.le (Q x)) (traceExtension hT.le (Q₁ x) t) t := by
    have ht₀ := Ioo_subset_Icc_self ht
    have he : traceExtension hT.le (Q₁ x) t = Q₁ x ⟨t,ht₀⟩ := by
      unfold traceExtension
      rw [projIcc_of_mem hT.le ht₀]
    rw [he]
    exact (hD x hx ⟨t,ht₀⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨M,w,W₀,hM,_,hW₀,hGram,_⟩ := exists_transverseHistory_smooth_of_frameTraces
    hT hC hKf hL hGap hO Q Q₁ V H fShift hQ hQ₁ hfShift hFrame hInner hD₁ hV hH hFiber
  obtain ⟨_,_,_,hCoeffs⟩ := transverseHistory_traceCoefficients hT.le M hM Q Q₁ fShift hQ hQ₁ hfShift
  refine ⟨fun x => W₀ x+aConst x, hW₀.add haConst, fun x hx => ⟨?_,?_⟩⟩
  · obtain ⟨hW,hMean,_,_⟩ := hGram x hx
    change totalTimeIntegral hT.le (traceToLp hT.le (W₀ x+ContinuousMap.const _ (a x))) = T • a x
    rw [map_add, map_add, traceToLp_const_eq_timeConstant, totalTimeIntegral_timeConstant, hW, hMean, zero_add]
  · intro t P
    have hUnit (r : Icc (0:ℝ) T) : IsUnit (gramOperator (Q x r)) := by
      apply gramOperator_isUnit (Q x r) (inv_pos.mpr hKf)
      intro z
      rw [inv_mul_le_iff₀ hKf]
      exact hFiber x hx r z
    obtain ⟨hW,_,_,hExpr⟩ := hGram x hx
    have hRate := transverseHistory_rate_of_smoothReadout hT.le (Q x) (Q₁ x) (fShift x) (W₀ x) (w x)
      _ _ _ (hD x hx) hUnit hW (hCoeffs x).2.2 ((hCoeffs x).2.1 (w x)) hExpr t
    have hRate' := hRate.add_const (a x)
    apply hRate'.congr_deriv
    change P (fShift x t) - (2:ℝ) • P (Q₁ x t (W₀ x t)) =
      -(2:ℝ) • P (Q₁ x t ((W₀ x+aConst x) t)) + P (f x t)
    have hEval : fShift x t = f x t - (2:ℝ) • Q₁ x t (a x) := rfl
    rw [hEval]
    simp only [ContinuousMap.add_apply, show aConst x t = a x from rfl, map_sub, map_add, map_smul]
    module

end ChaplyginBlowup.Ray
