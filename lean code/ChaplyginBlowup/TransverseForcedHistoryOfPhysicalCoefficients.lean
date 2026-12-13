import ChaplyginBlowup.TransverseForcedHistoryOfFrame
import ChaplyginBlowup.SlabOperatorCalculus

/-! The physical transported frame and curvature give the Hilbert
historical equation through their actual time multiplication operators. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational ChaplyginBlowup.Acoustic

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 13000000 in
theorem exists_transverseForcedHistory_of_physicalCoefficients
    {T K Kf L : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-K*(T/Real.pi)^2)
    (Q Q₁ Q₂ : ℝ → E →L[ℝ] F) (A H : ℝ → F →L[ℝ] F)
    (hQd : ∀ t ∈ Icc 0 T, HasDerivAt Q (Q₁ t) t)
    (hQ₁d : ∀ t ∈ Icc 0 T, HasDerivAt Q₁ (Q₂ t) t)
    (hQ₂ : ContinuousOn Q₂ (Icc 0 T))
    (hA : ContinuousOn A (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hFrame₁ : ∀ t ∈ Icc 0 T, Q₁ t = (A t).comp (Q t))
    (hFrame₂ : ∀ t ∈ Icc 0 T, Q₂ t = -((H t).comp (Q t)))
    (hAmax : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ L)
    (hHmax : ∀ t ∈ Icc 0 T, ∀ y : F, ⟪H t y,y⟫ ≤ K*‖y‖^2)
    (hFibre : ∀ t ∈ Icc 0 T, ∀ y : E, ‖y‖ ≤ Kf*‖Q t y‖)
    (f : Trace T F) (w₀ : E) :
    ∃ W : Trace T E, totalTimeIntegral hT.le (traceToLp hT.le W) = T • w₀ ∧
      ∀ t : Icc (0:ℝ) T,
        let N := Ring.inverse (gramOperator (Q t))
        HasDerivWithinAt (traceExtension hT.le W)
          (N ((Q t).adjoint (f t))-(2:ℝ) • N ((Q t).adjoint (Q₁ t (W t)))) (Icc 0 T) t := by
  have hQ : ContinuousOn Q (Icc 0 T) := fun t ht => (hQd t ht).continuousAt.continuousWithinAt
  have hQ₁ : ContinuousOn Q₁ (Icc 0 T) := fun t ht => (hQ₁d t ht).continuousAt.continuousWithinAt
  obtain ⟨U,hU⟩ := exists_timeOperator_action Q hQ
  obtain ⟨U₁,hU₁⟩ := exists_timeOperator_action Q₁ hQ₁
  obtain ⟨U₂,hU₂⟩ := exists_timeOperator_action Q₂ hQ₂
  obtain ⟨AL,hAL⟩ := exists_timeOperator_action A hA
  obtain ⟨HL,hHL⟩ := exists_timeOperator_action H hH
  have hDomain : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_timeInterior T).mono fun _ ht => Ioo_subset_Icc_self ht
  have hU₁Eq : U₁ = AL.comp U := by
    ext y : 1
    apply Lp.ext
    filter_upwards [hU₁ y,hAL (U y),hU y,hDomain] with t h1 h2 h3 ht
    change U₁ y t = AL (U y) t
    rw [h1,h2,h3,hFrame₁ t ht,comp_apply]
  have hU₂Eq : U₂ = -(HL.comp U) := by
    ext y : 1
    apply Lp.ext
    filter_upwards [hU₂ y,hHL (U y),hU y,Lp.coeFn_neg (HL (U y)),hDomain] with t h1 h2 h3 h4 ht
    change U₂ y t = (-HL (U y) : TimeL2 T F) t
    rw [h1,h4]
    change Q₂ t (y t) = -(HL (U y) t)
    rw [h2,h3,hFrame₂ t ht,neg_apply,comp_apply]
  have hLo (y : TimeL2 T E) : ‖y‖ ≤ Kf*‖U y‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hU y,hDomain] with t hy ht
    rw [hy]
    exact hFibre t ht (y t)
  have hALmax : ‖AL‖ ≤ L := by
    apply opNorm_le_bound _ hL
    intro y
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hAL y,hDomain] with t hy ht
    rw [hy]
    exact (A t).le_of_opNorm_le (hAmax t ht) (y t)
  have hHLmax (y : TimeL2 T F) : ⟪HL y,y⟫ ≤ K*‖y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _)
      ((L2.integrable_inner (𝕜 := ℝ) y y).const_mul K)
    filter_upwards [hHL y,hDomain] with t hy ht
    rw [hy,real_inner_self_eq_norm_sq]
    exact hHmax t ht (y t)
  obtain ⟨W,hW,_,hRate⟩ := exists_transverseForcedHistory_of_frame hT hK hKf hL hGap
    Q Q₁ Q₂ hQd hQ₁d hQ₂ hFibre U U₁ U₂ hU hU₁ hU₂ AL HL hU₁Eq hU₂Eq hALmax hHLmax hLo f w₀
  exact ⟨W,hW,hRate⟩

end ChaplyginBlowup.Ray
