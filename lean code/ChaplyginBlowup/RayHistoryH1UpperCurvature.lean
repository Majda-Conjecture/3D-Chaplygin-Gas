import ChaplyginBlowup.RayHistoryH1Form

/-! The one-ended estimate for Lemma 6.1 on the full time Sobolev space. -/

noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev

/-- Positive curvature controls the potential on the continuous trace.
The kinetic energy uses the weak derivative of the same competitor. -/
theorem historyForm_coercive_of_upper_curvature {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (budget : K*T^2 ≤ 1) {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (upper : ∀ t ∈ Icc 0 T, ∀ x, ⟪H t x,x⟫_ℝ ≤ K*‖x‖^2)
    (w : H1 (E := Space) T) (zeroTrace : trace hT w (leftEndpoint hT.le) = 0) :
    (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w := by
  let y := traceExtension hT.le (trace hT w)
  have cy : Continuous y := (trace hT w).continuous.comp continuous_projIcc
  have potential : ⟪historyPotential hT hH w,(w : Graph T Space).fst⟫_ℝ =
      ∫ t in 0..T, ⟪H t (y t),y t⟫_ℝ := by
    rw [L2.inner_def,intervalIntegral.integral_of_le hT.le]
    apply integral_congr_ae
    filter_upwards [historyPotential_ae hT hH w,trace_ae_eq hT w] with t hp ht
    rw [hp,ht]
  have cap : (∫ t in 0..T, ⟪H t (y t),y t⟫_ℝ) ≤ ∫ t in 0..T, K*‖y t‖^2 := intervalIntegral.integral_mono_on hT.le
    (((hH.clm_apply cy.continuousOn).inner cy.continuousOn).intervalIntegrable_of_Icc hT.le)
    (((cy.norm.pow 2).const_mul K).intervalIntegrable 0 T) (fun t ht => upper t ht (y t))
  have mass : ‖(w : Graph T Space).fst‖^2 = ∫ t in 0..T, ‖y t‖^2 :=
    timeL2_norm_sq_of_ae hT.le (trace_ae_eq hT w)
  rw [intervalIntegral.integral_const_mul,← mass] at cap
  have oneEnd := H1_poincare_one_end hT w zeroTrace
  have half : (∫ t in 0..T, ⟪H t (y t),y t⟫_ℝ) ≤ (1/2)*‖(w : Graph T Space).snd‖^2 := calc
    _ ≤ K*‖(w : Graph T Space).fst‖^2 := cap
    _ ≤ K*(T^2/2*‖(w : Graph T Space).snd‖^2) := mul_le_mul_of_nonneg_left oneEnd hK
    _ = (K*T^2/2)*‖(w : Graph T Space).snd‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [budget]) (sq_nonneg _)
  rw [historyForm,real_inner_self_eq_norm_sq,potential]
  linarith only [half]

end ChaplyginBlowup.Ray
