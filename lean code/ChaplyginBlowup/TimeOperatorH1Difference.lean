import ChaplyginBlowup.TimeOperatorH1Bounds

/-! Differences of actual time multiplier maps on a common H¹ carrier. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- A single coefficient difference controls the difference on the same input. -/
theorem timeOperator_sub_norm_le {T C : ℝ} (A B : ℝ → E →L[ℝ] F)
    (hC : ∀ t ∈ Icc 0 T, ‖A t-B t‖ ≤ C)
    (u : TimeL2 T E) (w z : TimeL2 T F)
    (hw : (w : ℝ → F) =ᵐ[timeMeasure T] fun t => A t (u t))
    (hz : (z : ℝ → F) =ᵐ[timeMeasure T] fun t => B t (u t)) :
    ‖w-z‖ ≤ C*‖u‖ := by
  apply timeOperator_norm_le (fun t => A t-B t) hC
  filter_upwards [hw,hz,Lp.coeFn_sub w z] with t ha hb hsub
  rw [hsub,Pi.sub_apply,ha,hb,sub_apply]

omit [CompleteSpace F] in
/-- On the same zero-left-endpoint input, the derivative difference uses
one coefficient difference and one derivative-coefficient difference. -/
theorem H1_derivative_difference_norm_le {T C D : ℝ} (hT : 0 < T) (hD : 0 ≤ D)
    (A B dA dB : ℝ → E →L[ℝ] F)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hdA : ContinuousOn dA (Icc 0 T)) (hdB : ContinuousOn dB (Icc 0 T))
    (hC : ∀ t ∈ Icc 0 T, ‖A t-B t‖ ≤ C)
    (hDC : ∀ t ∈ Icc 0 T, ‖dA t-dB t‖ ≤ D)
    (u : H1 (E := E) T) (w z : H1 (E := F) T)
    (hu : trace hT u (leftEndpoint hT.le) = 0)
    (hw : ((w : Graph T F).snd : ℝ → F) =ᵐ[timeMeasure T]
      fun t => dA t ((u : Graph T E).fst t)+A t ((u : Graph T E).snd t))
    (hz : ((z : Graph T F).snd : ℝ → F) =ᵐ[timeMeasure T]
      fun t => dB t ((u : Graph T E).fst t)+B t ((u : Graph T E).snd t)) :
    ‖((w-z : H1 (E := F) T) : Graph T F).snd‖ ≤ (C+D*T)*‖(u : Graph T E).snd‖ := by
  apply H1_derivative_norm_le_of_timeOperator hT hD (fun t => A t-B t) (fun t => dA t-dB t)
    (hA.sub hB) (hdA.sub hdB) hC hDC u (w-z) hu
  filter_upwards [hw,hz,Lp.coeFn_sub (w : Graph T F).snd (z : Graph T F).snd] with t ha hb hsub
  change ((w : Graph T F).snd-(z : Graph T F).snd) t = _
  rw [hsub,Pi.sub_apply,ha,hb,sub_apply,sub_apply]
  abel

omit [CompleteSpace E] [CompleteSpace F] in
/-- Pay the difference in the input and in the time-dependent operator separately. -/
theorem timeOperator_twoInputs_sub_norm_le {T C D : ℝ}
    (A B : ℝ → E →L[ℝ] F) (hA : ContinuousOn A (Icc 0 T))
    (hC : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ C) (hD : ∀ t ∈ Icc 0 T, ‖A t-B t‖ ≤ D)
    (u v : TimeL2 T E) (w z : TimeL2 T F)
    (hw : (w : ℝ → F) =ᵐ[timeMeasure T] fun t => A t (u t))
    (hz : (z : ℝ → F) =ᵐ[timeMeasure T] fun t => B t (v t)) :
    ‖w-z‖ ≤ C*‖u-v‖+D*‖v‖ := by
  obtain ⟨M,hM⟩ := exists_timeOperator_action A hA
  have he : ((w-M v : TimeL2 T F) : ℝ → F) =ᵐ[timeMeasure T]
      fun t => A t ((u-v : TimeL2 T E) t) := by
    filter_upwards [hw,hM v,Lp.coeFn_sub w (M v),Lp.coeFn_sub u v] with t hw' hm hsub hsub'
    rw [hsub,Pi.sub_apply,hw',hm,hsub',Pi.sub_apply,map_sub]
  calc
    _ = ‖(w-M v)+(M v-z)‖ := congrArg norm (by abel)
    _ ≤ ‖w-M v‖+‖M v-z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (timeOperator_norm_le A hC _ _ he)
      (timeOperator_sub_norm_le A B hD v (M v) z (hM v) hz)

end ChaplyginBlowup.TimeSobolev
