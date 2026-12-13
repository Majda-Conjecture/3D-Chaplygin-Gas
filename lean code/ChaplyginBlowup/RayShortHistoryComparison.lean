import ChaplyginBlowup.RayShortHistoryAction

/-! Construct the short transverse competitor and its action bound. The
projection and its derivative are explicit, and the path belongs to the full
time H¹ space used by history minimality. -/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev

set_option maxHeartbeats 1500000 in
theorem exists_short_transverse_history_comparison {T L A B : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hLength : L⁻¹ ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {d dd : ℝ → Space} (hdd : ContinuousOn dd (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt d (dd t) t)
    (hdUnit : ∀ t ∈ Icc 0 T, ‖d t‖ = 1)
    (hddBound : ∀ t ∈ Icc 0 T, ‖dd t‖ ≤ A)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    (hHBound : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ B)
    (Y : Space) (hY : ⟪d T, Y⟫ = 0) :
    ∃ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 ∧
      trace hT w (rightEndpoint hT.le) = Y ∧
      (∀ t : Icc (0 : ℝ) T, ⟪d t, trace hT w t⟫ = 0) ∧
      historyForm hT hH w w ≤ (2*L+8*A^2/L+B/L)*‖Y‖^2 := by
  let a := T-L⁻¹
  have ha : 0 ≤ a := sub_nonneg.mpr hLength
  have haT : a ≤ T := sub_le_self T (inv_nonneg.mpr hL.le)
  have hEnd : L*(T-a) = 1 := by
    dsimp only [a]
    rw [sub_sub_cancel, mul_inv_cancel₀ hL.ne']
  let p (t : ℝ) := movingPlaneProjection (d t) Y
  let dp (t : ℝ) := -(⟪dd t, Y⟫ • d t+⟪d t, Y⟫ • dd t)
  have hc : ContinuousOn d (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hcY : ContinuousOn (fun _ : ℝ => Y) (Icc 0 T) := continuousOn_const
  have hcInner : ContinuousOn (fun t => ⟪d t, Y⟫) (Icc 0 T) := hc.inner hcY
  have hcdInner : ContinuousOn (fun t => ⟪dd t, Y⟫) (Icc 0 T) := hdd.inner hcY
  have hp : ContinuousOn p (Icc 0 T) := by
    change ContinuousOn (fun t => Y-⟪d t, Y⟫ • d t) (Icc 0 T)
    exact hcY.sub (hcInner.smul hc)
  have hdp : ContinuousOn dp (Icc 0 T) :=
    ((hcdInner.smul hc).add (hcInner.smul hdd)).neg
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt p (dp t) t :=
    movingPlaneProjection_hasDerivAt (hd t ht) Y
  obtain ⟨w, hwTrace, hwDeriv⟩ := exists_shortHistoryGraph hT ha hL.le hp hdp hDeriv
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [hwTrace]
    exact shortHistoryPath_zero hL.le ha p
  · rw [hwTrace]
    change shortHistoryPath a L p T = Y
    rw [shortHistoryPath_eq hL.le haT p, hEnd, one_smul]
    exact movingPlaneProjection_eq_self hY
  · intro t
    rw [hwTrace]
    change ⟪d t, max 0 (L*((t:ℝ)-a)) • movingPlaneProjection (d t) Y⟫ = 0
    rw [real_inner_smul_right, movingPlaneProjection_tangent (hdUnit t t.property), mul_zero]
  · have hBound := shortHistoryGraph_action_le hT ha haT hL.le
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hA) hB hEnd hp hdp hH Y
      (fun t ht => movingPlaneProjection_norm_le (hdUnit t ⟨ha.trans ht.1, ht.2⟩) Y)
      (fun t ht => (movingPlaneProjection_derivative_norm_le
        (hdUnit t ⟨ha.trans ht.1, ht.2⟩) Y).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hddBound t ⟨ha.trans ht.1, ht.2⟩) (by norm_num))
            (norm_nonneg Y)))
      (fun t ht => hHBound t ⟨ha.trans ht.1, ht.2⟩) w hwTrace hwDeriv
    apply hBound.trans_eq
    dsimp only [a]
    rw [sub_sub_cancel]
    field_simp
    ring

end ChaplyginBlowup.Ray
