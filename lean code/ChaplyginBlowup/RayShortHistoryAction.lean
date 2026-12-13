import ChaplyginBlowup.RayShortHistoryGraph
import ChaplyginBlowup.RayHistoryH1Form

/-! The short history competitor has the manuscript's localized kinetic
and potential budget, with the cutoff length kept in the estimate. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev

theorem shortHistoryGraph_action_le {T a L D B : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (haT : a ≤ T) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hEnd : L*(T-a) = 1)
    {p dp : ℝ → Space} (hp : ContinuousOn p (Icc 0 T))
    (hdp : ContinuousOn dp (Icc 0 T))
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (Y : Space) (hpBound : ∀ t ∈ Icc a T, ‖p t‖ ≤ ‖Y‖)
    (hdpBound : ∀ t ∈ Icc a T, ‖dp t‖ ≤ D*‖Y‖)
    (hHBound : ∀ t ∈ Icc a T, ‖H t‖ ≤ B)
    (w : H1 (E := Space) T)
    (hwTrace : ∀ t : Icc (0 : ℝ) T, trace hT w t = shortHistoryPath a L p t)
    (hwDeriv : ((w : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
      (Ici a).indicator (fun t => L • p t+(L*(t-a)) • dp t)) :
    historyForm hT hH w w ≤ (T-a)*(2*L^2+2*D^2+B)*‖Y‖^2 := by
  let q (t : ℝ) := L • p t+(L*(t-a)) • dp t
  let u := shortHistoryPath a L p
  let energy (t : ℝ) := ‖q t‖^2-⟪H t (u t), u t⟫
  have hu : ContinuousOn u (Icc 0 T) :=
    ((continuous_const.max (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn).smul hp
  have hq : ContinuousOn q (Icc 0 T) :=
    (hp.const_smul L).add
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn.smul hdp)
  have hEnergy : ContinuousOn energy (Icc 0 T) :=
    (hq.norm.pow 2).sub ((hH.clm_apply hu).inner hu)
  have hLocal : historyForm hT hH w w = ∫ t in a..T, energy t := by
    calc
      historyForm hT hH w w = ∫ t, (Ioi a).indicator energy t ∂timeMeasure T := by
        rw [historyForm_self_eq_integral, intervalIntegral.integral_of_le hT.le]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
          hwDeriv, ae_mono Measure.restrict_le_self (Measure.ae_ne volume a)] with t ht hd hne
        have htr : traceExtension hT.le (trace hT w) t = shortHistoryPath a L p t := by
          rw [traceExtension, projIcc_of_mem _ (Ioc_subset_Icc_self ht)]
          exact hwTrace ⟨t, Ioc_subset_Icc_self ht⟩
        rw [hd, htr]
        by_cases hat : a < t
        · simp only [indicator, mem_Ioi, mem_Ici, if_pos hat, if_pos hat.le]
          rfl
        · have hta : t ≤ a := le_of_not_gt hat
          have hn : t ∉ Ici a := by
            intro h
            exact hne (le_antisymm hta h)
          simp only [indicator, mem_Ioi, if_neg hat, if_neg hn]
          rw [shortHistoryPath_zero hL hta p]
          simp only [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), map_zero,
            inner_zero_left, sub_self]
      _ = ∫ t in a..T, energy t := by
        rw [integral_indicator measurableSet_Ioi, timeMeasure,
          Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
          sup_eq_right.mpr ha, intervalIntegral.integral_of_le haT]
  have hPoint (t : ℝ) (ht : t ∈ Icc a T) :
      energy t ≤ (2*L^2+2*D^2+B)*‖Y‖^2 := by
    have hc₀ : 0 ≤ L*(t-a) := mul_nonneg hL (sub_nonneg.mpr ht.1)
    have hc₁ : L*(t-a) ≤ 1 := by
      rw [← hEnd]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hL
    have huBound : ‖u t‖ ≤ ‖Y‖ := by
      change ‖shortHistoryPath a L p t‖ ≤ _
      rw [shortHistoryPath_eq hL ht.1 p, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc₀]
      exact (mul_le_mul_of_nonneg_left (hpBound t ht) hc₀).trans
        (mul_le_of_le_one_left (norm_nonneg Y) hc₁)
    have hqBound : ‖q t‖ ≤ (L+D)*‖Y‖ := by
      calc
        _ ≤ ‖L • p t‖+‖(L*(t-a)) • dp t‖ := norm_add_le _ _
        _ = L*‖p t‖+(L*(t-a))*‖dp t‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hL, abs_of_nonneg hc₀]
        _ ≤ L*‖Y‖+D*‖Y‖ := add_le_add
          (mul_le_mul_of_nonneg_left (hpBound t ht) hL)
          ((mul_le_mul_of_nonneg_left (hdpBound t ht) hc₀).trans
            (mul_le_of_le_one_left (mul_nonneg hD (norm_nonneg Y)) hc₁))
        _ = _ := (add_mul _ _ _).symm
    have hKinetic : ‖q t‖^2 ≤ (2*L^2+2*D^2)*‖Y‖^2 := by
      calc
        _ ≤ ((L+D)*‖Y‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hqBound 2
        _ = (L+D)^2*‖Y‖^2 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (L-D)]) (sq_nonneg _)
    have hPotential : |⟪H t (u t), u t⟫| ≤ B*‖Y‖^2 := by
      calc
        _ ≤ ‖H t (u t)‖*‖u t‖ := abs_real_inner_le_norm _ _
        _ ≤ (B*‖u t‖)*‖u t‖ := mul_le_mul_of_nonneg_right
          ((H t).le_of_opNorm_le (hHBound t ht) _) (norm_nonneg _)
        _ = B*‖u t‖^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) huBound 2) hB
    change ‖q t‖^2-⟪H t (u t), u t⟫ ≤ _
    calc
      _ ≤ (2*L^2+2*D^2)*‖Y‖^2+B*‖Y‖^2 :=
        add_le_add hKinetic ((neg_le_abs _).trans hPotential)
      _ = _ := (add_mul _ _ _).symm
  rw [hLocal]
  calc
    _ ≤ ∫ _ in a..T, (2*L^2+2*D^2+B)*‖Y‖^2 :=
      intervalIntegral.integral_mono_on haT
        ((hEnergy.mono (Icc_subset_Icc_left ha)).intervalIntegrable_of_Icc haT)
        (intervalIntegrable_const) hPoint
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end ChaplyginBlowup.Ray
