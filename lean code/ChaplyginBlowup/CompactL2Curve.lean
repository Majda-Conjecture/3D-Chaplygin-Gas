import ChaplyginBlowup.AcousticIntegralBalance
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Uniformly compact spatial support turns pointwise smooth trajectories
into actual spatial L² trajectories. -/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

namespace ChaplyginBlowup.Sobolev

open Acoustic

variable {E : Type*} [NormedAddCommGroup E]

theorem spatialL2_norm_le_of_common_support
    {K : Set Space} (hK : IsCompact K) (u : Lp E 2 (volume : Measure Space))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ᵐ x ∂(volume : Measure Space), x ∉ K → u x = 0)
    (hB : ∀ᵐ x ∂(volume : Measure Space), ‖u x‖ ≤ δ) :
    ‖u‖ ≤ ((volume : Measure Space) K).toReal ^ (1/2:ℝ) * δ := by
  let μ := (volume : Measure Space).restrict K
  have he : K.indicator (u : Space → E) =ᵐ[volume] u := by
    filter_upwards [hS] with x hx
    by_cases h : x ∈ K
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h,hx h]
  have hTop : (((volume : Measure Space) K) ^ (1/2:ℝ)) * ENNReal.ofReal δ ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.measure_lt_top.ne).ne
      ENNReal.ofReal_ne_top
  have h := eLpNorm_le_of_ae_bound (p := (2:ℝ≥0∞)) (μ := μ)
    (ae_mono Measure.restrict_le_self hB)
  change eLpNorm (u : Space → E) 2 μ ≤ μ univ ^ (2:ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal δ at h
  rw [Measure.restrict_apply_univ, show (2:ℝ≥0∞).toReal⁻¹ = (1/2:ℝ) by norm_num] at h
  rw [Lp.norm_def,← eLpNorm_congr_ae he,eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet]
  have h' := ENNReal.toReal_mono hTop h
  simpa only [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hδ] using h'

/-- Comparison of two profiles of the same jointly continuous field on a
compact product, in the actual L² norm. -/
theorem continuousOn_spatialL2_of_common_support
    {I : Set ℝ} {K : Set Space} (hI : IsCompact I) (hK : IsCompact K)
    {f : SpaceTime → E} (hF : ContinuousOn f (I ×ˢ K))
    (hS : ∀ t ∈ I, ∀ x ∉ K, f (t,x) = 0)
    {u : ℝ → Lp E 2 (volume : Measure Space)}
    (hu : ∀ t ∈ I, (u t : Space → E) =ᵐ[volume] fun x => f (t,x)) :
    ContinuousOn u I := by
  have hUC := (hI.prod hK).uniformContinuousOn_of_continuous hF
  intro a ha
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let C := ((volume : Measure Space) K).toReal ^ (1/2:ℝ)
  have hC : 0 ≤ C := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let η := ε/(C+1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuousOn_iff.1 hUC η hη
  refine ⟨δ,hδ,fun t ht hta => ?_⟩
  rw [dist_eq_norm]
  have hAE : (u t-u a : Lp E 2 (volume : Measure Space)) =ᵐ[volume]
      fun x => f (t,x)-f (a,x) := by
    filter_upwards [Lp.coeFn_sub (u t) (u a),hu t ht,hu a ha] with x h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
  have h₁ : ∀ᵐ x ∂(volume : Measure Space), x ∉ K → (u t-u a) x = 0 := by
    filter_upwards [hAE] with x hx
    intro h
    rw [hx,hS t ht x h,hS a ha x h,sub_zero]
  have h₂ : ∀ᵐ x ∂(volume : Measure Space), ‖(u t-u a) x‖ ≤ η := by
    filter_upwards [hAE] with x hx
    rw [hx]
    by_cases h : x ∈ K
    · have hdist : dist (t,x) (a,x) < δ := by simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hta
      simpa only [dist_eq_norm] using (hMod (t,x) ⟨ht,h⟩ (a,x) ⟨ha,h⟩ hdist).le
    · rw [hS t ht x h,hS a ha x h,sub_zero,norm_zero]
      exact hη.le
  have hB := spatialL2_norm_le_of_common_support hK (u t-u a) hη.le h₁ h₂
  apply hB.trans_lt
  change C*(ε/(C+1)) < ε
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hε])

section Differentiation

variable [NormedSpace ℝ E]

set_option maxHeartbeats 5800000 in
theorem spatialL2_hasDerivWithinAt_of_common_support
    {a₀ S : ℝ} {K : Set Space} (hK : IsCompact K)
    {f d : SpaceTime → E} (hd : ContinuousOn d (Icc a₀ S ×ˢ K))
    (hDf : ∀ t ∈ Icc a₀ S, ∀ x, HasDerivWithinAt (fun r => f (r,x)) (d (t,x)) (Icc a₀ S) t)
    (hS : ∀ t ∈ Icc a₀ S, ∀ x ∉ K, f (t,x) = 0 ∧ d (t,x) = 0)
    {u du : ℝ → Lp E 2 (volume : Measure Space)}
    (hu : ∀ t ∈ Icc a₀ S, (u t : Space → E) =ᵐ[volume] fun x => f (t,x))
    (hdu : ∀ t ∈ Icc a₀ S, (du t : Space → E) =ᵐ[volume] fun x => d (t,x))
    {a : ℝ} (ha : a ∈ Icc a₀ S) :
    HasDerivWithinAt u (du a) (Icc a₀ S) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let C := ((volume : Measure Space) K).toReal ^ (1/2:ℝ)
  have hC : 0 ≤ C := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let η := ε/(C+1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hd) η hη
  refine ⟨δ,hδ,fun t ht hta => ?_⟩
  have htI := ht.1
  have hne : t ≠ a := fun he => ht.2 (mem_singleton_iff.2 he)
  have hDiff : t-a ≠ 0 := sub_ne_zero.2 hne
  let W := slope u a t - du a
  have hW : (W : Space → E) =ᵐ[volume] fun x =>
      (t-a)⁻¹ • (f (t,x)-f (a,x)) - d (a,x) := by
    rw [show W = (t-a)⁻¹ • (u t-u a) - du a by rfl]
    filter_upwards [Lp.coeFn_sub ((t-a)⁻¹ • (u t-u a)) (du a),
      Lp.coeFn_smul ((t-a)⁻¹) (u t-u a),Lp.coeFn_sub (u t) (u a),
      hu t htI,hu a ha,hdu a ha] with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,Pi.sub_apply,h₄,h₅,h₆]
  have hOutside (x : Space) (hx : x ∉ K) :
      (t-a)⁻¹ • (f (t,x)-f (a,x)) - d (a,x) = 0 := by
    simp only [(hS t htI x hx).1,(hS a ha x hx).1,(hS a ha x hx).2,sub_self,smul_zero]
  have hPoint (x : Space) (hx : x ∈ K) :
      ‖(t-a)⁻¹ • (f (t,x)-f (a,x)) - d (a,x)‖ ≤ η := by
    let G (r : ℝ) := f (r,x) - (r-a) • d (a,x)
    let J := uIcc a t
    have hJ : J ⊆ Icc a₀ S := uIcc_subset_Icc ha htI
    have hD (r : ℝ) (hr : r ∈ J) : HasDerivWithinAt G (d (r,x)-d (a,x)) J r := by
      have h := ((hasDerivAt_id' r).sub_const a).smul_const (d (a,x))
      simpa only [G,Pi.sub_def,one_smul] using ((hDf r (hJ hr) x).mono hJ).sub h.hasDerivWithinAt
    have hBd (r : ℝ) (hr : r ∈ J) : ‖d (r,x)-d (a,x)‖ ≤ η := by
      have hr' : dist r a ≤ dist t a := by
        simpa only [dist_comm] using Real.dist_left_le_of_mem_uIcc hr
      have hab : dist (r,x) (a,x) < δ := by
        simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hr'.trans_lt hta
      simpa only [dist_eq_norm] using (hMod (r,x) ⟨hJ hr,hx⟩ (a,x) ⟨ha,hx⟩ hab).le
    have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hBd (convex_uIcc a t)
      left_mem_uIcc right_mem_uIcc
    have hE : (t-a)⁻¹ • (f (t,x)-f (a,x)) - d (a,x) = (t-a)⁻¹ • (G t - G a) := by
      dsimp only [G]
      simp only [sub_self,zero_smul,sub_zero,smul_sub,smul_smul,inv_mul_cancel₀ hDiff,one_smul]
      abel
    rw [hE,norm_smul,norm_inv]
    exact (mul_le_mul_of_nonneg_left hMV (inv_nonneg.mpr (norm_nonneg _))).trans_eq
      (by rw [mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.2 hDiff),mul_one])
  have hWS : ∀ᵐ x ∂(volume : Measure Space), x ∉ K → W x = 0 := by
    exact hW.mono fun x hx h => hx.trans (hOutside x h)
  have hWB : ∀ᵐ x ∂(volume : Measure Space), ‖W x‖ ≤ η := by
    filter_upwards [hW] with x hx
    rw [hx]
    by_cases h : x ∈ K
    · exact hPoint x h
    · rw [hOutside x h,norm_zero]
      exact hη.le
  rw [dist_eq_norm]
  have hN := spatialL2_norm_le_of_common_support hK W hη.le hWS hWB
  apply hN.trans_lt
  change C*(ε/(C+1)) < ε
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hε])

set_option maxHeartbeats 5600000 in
/-- A smooth field with common compact support has an actual C¹ trajectory
in spatial L² through the initial time, using the one-sided derivative there. -/
theorem exists_contDiffOn_spatialL2_of_smooth_support
    {T : ℝ} {K : Set Space} (hK : IsCompact K)
    {f : SpaceTime → E}
    (hf : ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ (univ : Set Space)))
    (hF : ∀ t ∈ Ico 0 T, ∀ x ∉ K, f (t,x) = 0) :
    ∃ u : ℝ → Lp E 2 (volume : Measure Space), ContDiffOn ℝ 1 u (Ico 0 T) ∧
      ∀ t ∈ Ico 0 T, (u t : Space → E) =ᵐ[volume] fun x => f (t,x) := by
  let I := Ico (0:ℝ) T
  let J := I ×ˢ (univ : Set Space)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Ico _ _
  have hJ : UniqueDiffOn ℝ J := hI.prod uniqueDiffOn_univ
  let d (z : SpaceTime) := fderivWithin ℝ f J z (1,0)
  have hd : ContinuousOn d J :=
    ((hf.fderivWithin hJ (m := 0) (by simp)).continuousOn.clm_apply continuousOn_const)
  have hDf (t : ℝ) (ht : t ∈ I) (x : Space) :
      HasDerivWithinAt (fun r => f (r,x)) (d (t,x)) I t := by
    have hm : HasDerivAt (fun r : ℝ => (r,x)) ((1,0) : SpaceTime) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    have hm' : MapsTo (fun r : ℝ => (r,x)) I J := fun _ hr => ⟨hr,mem_univ x⟩
    exact ((hf.differentiableOn (by simp)) (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt t hm.hasDerivWithinAt hm'
  have hD₀ (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : d (t,x) = 0 := by
    have hz := (hasDerivWithinAt_const t I (0:E)).congr_of_mem (fun r hr => hF r hr x hx) ht
    have he := hz.derivWithin (hI t ht)
    rwa [(hDf t ht x).derivWithin (hI t ht)] at he
  have hMem (g : SpaceTime → E) (hG : ContinuousOn g J)
      (hZ : ∀ t ∈ I, ∀ x ∉ K, g (t,x) = 0) (t : ℝ) (ht : t ∈ I) :
      MemLp (fun x => g (t,x)) 2 (volume : Measure Space) := by
    have hcont : Continuous (fun x : Space => g (t,x)) := by
      apply continuousOn_univ.1
      exact hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht,trivial⟩)
    apply hcont.memLp_of_hasCompactSupport
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => by
      by_contra h
      exact hx (hZ t ht x h)) hK.isClosed
  let U (g : SpaceTime → E) (hG : ContinuousOn g J)
      (hZ : ∀ t ∈ I, ∀ x ∉ K, g (t,x) = 0) (t : ℝ) : Lp E 2 (volume : Measure Space) :=
    if ht : t ∈ I then (hMem g hG hZ t ht).toLp _ else 0
  have hRep (g : SpaceTime → E) (hG : ContinuousOn g J)
      (hZ : ∀ t ∈ I, ∀ x ∉ K, g (t,x) = 0) (t : ℝ) (ht : t ∈ I) :
      (U g hG hZ t : Space → E) =ᵐ[volume] fun x => g (t,x) := by
    unfold U
    rw [dif_pos ht]
    exact (hMem g hG hZ t ht).coeFn_toLp
  let u := U f hf.continuousOn hF
  let du := U d hd hD₀
  have hLocal (t : ℝ) (ht : t ∈ I) :
      ∃ S : ℝ, t ∈ Icc 0 S ∧ Icc 0 S ⊆ I ∧ Icc 0 S ∈ 𝓝[I] t := by
    let S := (t+T)/2
    have htS : t < S := by dsimp only [S]; linarith [ht.2]
    have hST : S < T := by dsimp only [S]; linarith [ht.2]
    refine ⟨S,⟨ht.1,htS.le⟩,fun _ hs => ⟨hs.1,hs.2.trans_lt hST⟩,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htS)] with r hr hs
    exact ⟨hr.1,hs.le⟩
  have hDU (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt u (du t) I t := by
    obtain ⟨S,htS,hSI,hN⟩ := hLocal t ht
    apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ hN
    exact spatialL2_hasDerivWithinAt_of_common_support hK (hd.mono (prod_mono hSI (subset_univ _)))
      (fun r hr x => (hDf r (hSI hr) x).mono hSI)
      (fun r hr x hx => ⟨hF r (hSI hr) x hx,hD₀ r (hSI hr) x hx⟩)
      (fun r hr => hRep f hf.continuousOn hF r (hSI hr))
      (fun r hr => hRep d hd hD₀ r (hSI hr)) htS
  have hcDu : ContinuousOn du I := by
    intro t ht
    obtain ⟨S,htS,hSI,hN⟩ := hLocal t ht
    apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ hN
    exact continuousOn_spatialL2_of_common_support isCompact_Icc hK
      (hd.mono (prod_mono hSI (subset_univ _))) (fun r hr => hD₀ r (hSI hr))
      (fun r hr => hRep d hd hD₀ r (hSI hr)) t htS
  refine ⟨u,(contDiffOn_one_iff_derivWithin hI).2 ⟨fun t ht => (hDU t ht).differentiableWithinAt,?_⟩,
    hRep f hf.continuousOn hF⟩
  exact hcDu.congr (fun t ht => (hDU t ht).derivWithin (hI t ht))

end Differentiation

end ChaplyginBlowup.Sobolev
