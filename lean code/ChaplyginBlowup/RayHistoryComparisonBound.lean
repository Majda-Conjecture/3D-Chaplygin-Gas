import ChaplyginBlowup.RayShortHistoryComparison

/-! The ray equation supplies the actual transverse comparison path and
its polynomial history budget. No lower bound on the ray magnitude enters. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev

set_option maxHeartbeats 2000000 in
theorem exists_ray_history_comparison {T A B : ℝ} (hT : 0 < T)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    {M H : ℝ → Space →L[ℝ] Space} {m : ℝ → Space}
    (hM : ContinuousOn M (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, HasDerivAt m (-((M t).adjoint (m t))) t)
    (hm₀ : ∀ t ∈ Icc 0 T, m t ≠ 0)
    (hMBound : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ A)
    (hHBound : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ B)
    (Y : Space) (hY : ⟪m T, Y⟫ = 0) :
    ∃ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 ∧
      trace hT w (rightEndpoint hT.le) = Y ∧
      (∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT w t⟫ = 0) ∧
      historyForm hT hH w w ≤ 11*(T⁻¹+1+A+Real.sqrt B)*‖Y‖^2 := by
  let L := T⁻¹+1+A+Real.sqrt B
  have hL : 0 < L := by dsimp only [L]; positivity
  have hTL : T⁻¹ ≤ L := by dsimp only [L]; linarith only [hA, Real.sqrt_nonneg B]
  have hLength : L⁻¹ ≤ T := (inv_le_comm₀ hL hT).mpr hTL
  let d (t : ℝ) := NormedSpace.normalize (m t)
  let G (t : ℝ) := (M t).adjoint (d t)
  let dd (t : ℝ) := -(movingPlaneProjection (d t) (G t))
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt d (dd t) t :=
    normalized_ray_hasDerivAt (hm t ht) (hm₀ t ht)
  have hdc : ContinuousOn d (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc 0 T) :=
    (((adjoint (𝕜 := ℝ) (E := Space) (F := Space)).continuous.comp_continuousOn hM).clm_apply hdc)
  have hdd : ContinuousOn dd (Icc 0 T) := by
    change ContinuousOn (fun t => -(G t-⟪d t, G t⟫ • d t)) (Icc 0 T)
    have hi : ContinuousOn (fun t => ⟪d t, G t⟫) (Icc 0 T) := hdc.inner hGc
    exact (hGc.sub (hi.smul hdc)).neg
  have hdUnit (t : ℝ) (ht : t ∈ Icc 0 T) : ‖d t‖ = 1 :=
    NormedSpace.norm_normalize (hm₀ t ht)
  have hddBound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖dd t‖ ≤ A :=
    (normalized_ray_derivative_norm_le (M t) (hm₀ t ht)).trans (hMBound t ht)
  have hdY : ⟪d T, Y⟫ = 0 := by
    change ⟪‖m T‖⁻¹ • m T, Y⟫ = 0
    rw [real_inner_smul_left, hY, mul_zero]
  obtain ⟨w, hw₀, hwT, hwTang, hwBound⟩ :=
    exists_short_transverse_history_comparison hT hL hLength hA hB hdd hd hdUnit
      hddBound hH hHBound Y hdY
  refine ⟨w, hw₀, hwT, ?_, hwBound.trans ?_⟩
  · intro t
    calc
      ⟪m t, trace hT w t⟫ = ⟪‖m t‖ • d t, trace hT w t⟫ :=
        congrArg (fun z : Space => ⟪z, trace hT w t⟫) (NormedSpace.norm_smul_normalize (m t)).symm
      _ = 0 := by rw [real_inner_smul_left, hwTang t, mul_zero]
  · have hAL : A ≤ L := by dsimp only [L]; linarith only [inv_nonneg.mpr hT.le, Real.sqrt_nonneg B]
    have hBL : Real.sqrt B ≤ L := by dsimp only [L]; linarith only [inv_nonneg.mpr hT.le, hA]
    have hA₂ : A^2/L ≤ L := (div_le_iff₀ hL).mpr (by
      simpa only [pow_two] using pow_le_pow_left₀ hA hAL 2)
    have hB₂ : B/L ≤ L := (div_le_iff₀ hL).mpr (by
      simpa only [Real.sq_sqrt hB, pow_two] using
        pow_le_pow_left₀ (Real.sqrt_nonneg B) hBL 2)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖Y‖)
    change 2*L+8*A^2/L+B/L ≤ 11*L
    rw [mul_div_assoc]
    linarith only [hA₂, hB₂]

end ChaplyginBlowup.Ray
