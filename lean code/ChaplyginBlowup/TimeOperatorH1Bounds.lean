import ChaplyginBlowup.TimeOperatorH1Map
import ChaplyginBlowup.TimeSobolevCalculus

/-! Quantitative comparison of the fixed path and its actual time-dependent
image. The reverse estimate uses a left inverse and one-endpoint Poincaré;
it does not require a small product of time and coefficient size. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A convenient weaker form of the one-endpoint Poincaré inequality. -/
theorem H1_norm_value_le_time_mul_derivative {T : ℝ} (hT : 0 < T)
    (u : H1 (E := E) T) (hu : trace hT u (leftEndpoint hT.le) = 0) :
    ‖(u : Graph T E).fst‖ ≤ T*‖(u : Graph T E).snd‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT.le (norm_nonneg _))).mp
  calc
    _ ≤ T^2/2*‖(u : Graph T E).snd‖^2 := H1_poincare_one_end hT u hu
    _ ≤ T^2*‖(u : Graph T E).snd‖^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg T]) (sq_nonneg _)
    _ = _ := (mul_pow _ _ 2).symm

omit [CompleteSpace E] [CompleteSpace F] in
/-- The norm of an actual time multiplier uses the coefficient bound on the
same closed interval. No differentiability is required for this estimate. -/
theorem timeOperator_norm_le {T C : ℝ} (A : ℝ → E →L[ℝ] F)
    (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ C)
    (u : TimeL2 T E) (w : TimeL2 T F)
    (hw : (w : ℝ → F) =ᵐ[timeMeasure T] fun t => A t (u t)) :
    ‖w‖ ≤ C*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hw,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht hmem
  rw [ht]
  exact (A t).le_of_opNorm_le (hA t (Ioc_subset_Icc_self hmem)) (u t)

omit [CompleteSpace F] in
/-- The forward derivative comparison includes the actual coefficient
product derivative; its constant grows polynomially in time and bounds. -/
theorem H1_derivative_norm_le_of_timeOperator {T C D : ℝ} (hT : 0 < T)
    (hD : 0 ≤ D) (A B : ℝ → E →L[ℝ] F)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hCA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ C) (hDB : ∀ t ∈ Icc 0 T, ‖B t‖ ≤ D)
    (u : H1 (E := E) T) (w : H1 (E := F) T)
    (hu : trace hT u (leftEndpoint hT.le) = 0)
    (hw : ((w : Graph T F).snd : ℝ → F) =ᵐ[timeMeasure T]
      fun t => B t ((u : Graph T E).fst t)+A t ((u : Graph T E).snd t)) :
    ‖(w : Graph T F).snd‖ ≤ (C+D*T)*‖(u : Graph T E).snd‖ := by
  obtain ⟨M,hM⟩ := exists_timeOperator_action A hA
  obtain ⟨N,hN⟩ := exists_timeOperator_action B hB
  have he : (w : Graph T F).snd = N (u : Graph T E).fst+M (u : Graph T E).snd := by
    apply Lp.ext
    filter_upwards [hw,hN (u : Graph T E).fst,hM (u : Graph T E).snd,
      Lp.coeFn_add (N (u : Graph T E).fst) (M (u : Graph T E).snd)] with t ht hn hm hadd
    exact ht.trans ((congrArg₂ (·+·) hn hm).symm.trans hadd.symm)
  calc
    _ = ‖N (u : Graph T E).fst+M (u : Graph T E).snd‖ := congrArg norm he
    _ ≤ ‖N (u : Graph T E).fst‖+‖M (u : Graph T E).snd‖ := norm_add_le _ _
    _ ≤ D*‖(u : Graph T E).fst‖+C*‖(u : Graph T E).snd‖ :=
      add_le_add (timeOperator_norm_le B hDB _ _ (hN _)) (timeOperator_norm_le A hCA _ _ (hM _))
    _ ≤ D*(T*‖(u : Graph T E).snd‖)+C*‖(u : Graph T E).snd‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (H1_norm_value_le_time_mul_derivative hT u hu) hD) le_rfl
    _ = _ := by ring

omit [CompleteSpace E] in
/-- Reverse comparison using the actual left inverse and `A'=M A`.
Poincaré is applied to the image path, so no smallness of `T*‖M‖` is needed. -/
theorem H1_derivative_norm_le_of_timeOperator_leftInverse {T C D : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (A : ℝ → E →L[ℝ] F) (R : ℝ → F →L[ℝ] E) (M : ℝ → F →L[ℝ] F)
    (hM : ContinuousOn M (Icc 0 T))
    (hR : ∀ t ∈ Icc 0 T, ‖R t‖ ≤ C) (hDM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ D)
    (hLeft : ∀ t ∈ Icc 0 T, ∀ z, R t (A t z) = z)
    (u : H1 (E := E) T) (w : H1 (E := F) T)
    (hw₀ : trace hT w (leftEndpoint hT.le) = 0)
    (hwValue : ((w : Graph T F).fst : ℝ → F) =ᵐ[timeMeasure T]
      fun t => A t ((u : Graph T E).fst t))
    (hwDeriv : ((w : Graph T F).snd : ℝ → F) =ᵐ[timeMeasure T]
      fun t => M t (A t ((u : Graph T E).fst t))+A t ((u : Graph T E).snd t)) :
    ‖(u : Graph T E).snd‖ ≤ C*(1+D*T)*‖(w : Graph T F).snd‖ := by
  obtain ⟨K,hK⟩ := exists_timeOperator_action M hM
  have he : ((u : Graph T E).snd : ℝ → E) =ᵐ[timeMeasure T]
      fun t => R t (((w : Graph T F).snd-K (w : Graph T F).fst) t) := by
    filter_upwards [hwValue,hwDeriv,hK (w : Graph T F).fst,
      Lp.coeFn_sub (w : Graph T F).snd (K (w : Graph T F).fst),
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t hv hd hk hsub ht
    rw [hsub,Pi.sub_apply,hd,hk,hv,add_sub_cancel_left,hLeft t (Ioc_subset_Icc_self ht)]
  calc
    _ ≤ C*‖(w : Graph T F).snd-K (w : Graph T F).fst‖ := timeOperator_norm_le R hR _ _ he
    _ ≤ C*(‖(w : Graph T F).snd‖+‖K (w : Graph T F).fst‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC
    _ ≤ C*(‖(w : Graph T F).snd‖+D*‖(w : Graph T F).fst‖) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (timeOperator_norm_le M hDM _ _ (hK _))) hC
    _ ≤ C*(‖(w : Graph T F).snd‖+D*(T*‖(w : Graph T F).snd‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (H1_norm_value_le_time_mul_derivative hT w hw₀) hD)) hC
    _ = _ := by ring

/-- The graph norm is controlled by its derivative at a fixed zero endpoint. -/
theorem H1_norm_sq_le_derivative_sq {T : ℝ} (hT : 0 < T)
    (u : H1 (E := E) T) (hu : trace hT u (leftEndpoint hT.le) = 0) :
    ‖u‖^2 ≤ (1+T^2)*‖(u : Graph T E).snd‖^2 := by
  change ‖(u : Graph T E)‖^2 ≤ _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have h := (sq_le_sq₀ (norm_nonneg (u : Graph T E).fst)
    (mul_nonneg hT.le (norm_nonneg (u : Graph T E).snd))).mpr
      (H1_norm_value_le_time_mul_derivative hT u hu)
  calc
    _ ≤ (T*‖(u : Graph T E).snd‖)^2+‖(u : Graph T E).snd‖^2 := add_le_add h le_rfl
    _ = _ := by ring

end ChaplyginBlowup.TimeSobolev
