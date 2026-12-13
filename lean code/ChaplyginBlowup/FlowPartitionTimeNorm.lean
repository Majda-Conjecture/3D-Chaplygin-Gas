import ChaplyginBlowup.FlowVariationalPartition
import ChaplyginBlowup.OpenAIGeometry.LpParameterIntegral
import ChaplyginBlowup.Equation
import ChaplyginBlowup.L2SliceIntegralNorm
import ChaplyginBlowup.TimeGeometricInterpolation
import ChaplyginBlowup.SobolevCompactSliceJets

/-! Square-integrability of a genuine partition term on the time slab.
The outer velocity derivative gives integrability, and the lower flow
derivatives provide finite pointwise bounds. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12800000 in
theorem memLp_flowPartition_of_uniform_lowerDerivatives (T : ℝ) (μ : Measure Space) [SFinite μ]
    (v Y : SpaceTime → Space) {n : ℕ} (c : OrderedFinpartition n)
    (D : Fin c.length → ℝ) (hD : ∀ i, 0 ≤ D i) (B : ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let G (z : SpaceTime) := iteratedFDeriv ℝ c.length (fun y => v (z.1,y)) (Y z)
    let J (i : Fin c.length) (z : SpaceTime) :=
      iteratedFDeriv ℝ (c.partSize i) (fun x => Y (z.1,x)) z.2
    let F (z : SpaceTime) := c.compAlongOrderedFinpartition (G z) (fun i => J i z)
    ContinuousOn G S → (∀ i, ContinuousOn (J i) S) →
    (∀ i z, z ∈ S → ‖J i z‖ ≤ D i) →
    (∀ t ∈ I, MemLp (fun x => G (t,x)) 2 μ ∧ lpNorm (fun x => G (t,x)) 2 μ ≤ B) →
    MemLp F 2 ((volume.restrict I).prod μ) := by
  intro I S G J F hG hJ hJbd hSlice
  let ν := (volume : Measure ℝ).restrict I
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  let N := ∏ i : Fin c.length, D i
  have hN : 0 ≤ N := prod_nonneg (fun i _ => hD i)
  have hJc : ContinuousOn (fun z i => J i z) S := continuousOn_pi.mpr hJ
  have hF : ContinuousOn F S :=
    (c.compAlongOrderedFinpartitionL ℝ Space Space Space).continuous_uncurry_of_multilinear.comp_continuousOn
      (hG.prodMk hJc)
  have hFm : AEStronglyMeasurable F (ν.prod μ) := by
    have hi : ∀ᵐ t ∂ν, t ∈ I := ae_restrict_mem measurableSet_Icc
    have hOn : ∀ᵐ z ∂ν.prod μ, z ∈ S :=
      (Measure.quasiMeasurePreserving_fst.ae hi).mono fun z hz => ⟨hz,mem_univ _⟩
    rw [← Measure.restrict_eq_self_of_ae_mem hOn]
    exact hF.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  apply EulerLpParameterIntegral.memLp_two_prod_of_uniform_slices ν μ F hFm (N*B)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
  obtain ⟨hG₂,hBound⟩ := hSlice t ht
  have hD₂ : MemLp (N • fun x => ‖G (t,x)‖) 2 μ := hG₂.norm.const_smul N
  have hPoint (x : Space) : ‖F (t,x)‖ ≤ N*‖G (t,x)‖ := by
    have hh : (∏ i : Fin c.length, ‖J i (t,x)‖) ≤ N :=
      prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hJbd i _ ⟨ht,mem_univ _⟩)
    exact (c.norm_compAlongOrderedFinpartition_le _ _).trans
      ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (mul_comm ..))
  have hFc : Continuous (fun x => F (t,x)) := continuousOn_univ.mp
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨ht,mem_univ x⟩))
  have hF₂ : MemLp (fun x => F (t,x)) 2 μ := hD₂.of_le hFc.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Pi.smul_apply,smul_eq_mul,Real.norm_of_nonneg (mul_nonneg hN (norm_nonneg _))]
      exact hPoint x)
  refine ⟨hF₂,?_⟩
  rw [toReal_eLpNorm hF₂.1]
  calc
    _ ≤ lpNorm (N • fun x => ‖G (t,x)‖) 2 μ := lpNorm_mono_real hD₂ hPoint
    _ = N*lpNorm (fun x => G (t,x)) 2 μ := by
      rw [lpNorm_const_smul]
      change ‖N‖ * lpNorm (fun x => ‖G (t,x)‖) 2 μ = N * lpNorm (fun x => G (t,x)) 2 μ
      rw [Real.norm_of_nonneg hN,lpNorm_norm hG₂.1]
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound hN

set_option maxHeartbeats 7150000 in
/-- Integrate the one high power of the velocity norm across the actual
time interval of the variational equation. -/
theorem integral_flowPartition_slice_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (s t : Icc (0:ℝ) T) (μ : Measure Space) [SFinite μ] [IsSeparable μ]
    {F : SpaceTime → E} {D : ℝ → ℝ} (hD : IntegrableOn D (Icc 0 T)) (hD₀ : ∀ u, 0 ≤ D u)
    {θ C : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hC : 0 ≤ C) :
    let W := uIcc (s:ℝ) (t:ℝ)
    MemLp F 2 ((volume.restrict W).prod μ) →
    (∀ u ∈ W, lpNorm (fun x => F (u,x)) 2 μ ≤ C*(D u)^θ) →
    (∫ u in W, lpNorm (fun x => F (u,x)) 2 μ) ≤ C*((∫ u in Icc 0 T, D u)^θ*T^(1-θ)) := by
  intro W hF hSlice
  let ν := (volume : Measure ℝ).restrict W
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_uIcc.measure_ne_top
  have hSub : W ⊆ Icc (0:ℝ) T := uIcc_subset_Icc s.property t.property
  have hDi : Integrable D ν := hD.mono_set hSub
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) ν := integrable_const _
  have hDt : 0 ≤ᵐ[ν] D := Eventually.of_forall hD₀
  have h1t : 0 ≤ᵐ[ν] (fun _ : ℝ => (1:ℝ)) := Eventually.of_forall fun _ => zero_le_one
  have he : (fun u => lpNorm (fun x => F (u,x)) 2 μ) ≤ᵐ[ν]
      fun u => C*(D u^θ*(1:ℝ)^(1-θ)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with u hu
    simpa only [Real.one_rpow,mul_one] using hSlice u hu
  have hN := integral_le_of_geometricMean_bound hDi h1 (integrable_lpNorm_slice hF)
    hDt h1t hθ hθ₁ hC he
  have hTime : (∫ u in W, D u) ≤ ∫ u in Icc 0 T, D u :=
    setIntegral_mono_set hD (Eventually.of_forall hD₀) (Eventually.of_forall hSub)
  have hLen : (∫ _ in W, (1:ℝ)) ≤ T := by
    rw [setIntegral_const,smul_eq_mul,mul_one,Measure.real_def]
    change ((volume : Measure ℝ) (Icc (min (s:ℝ) t) (max (s:ℝ) t))).toReal ≤ T
    rw [Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
    linarith only [max_le s.property.2 t.property.2,le_min s.property.1 t.property.1]
  refine hN.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact mul_le_mul (Real.rpow_le_rpow (integral_nonneg hD₀) hTime hθ)
    (Real.rpow_le_rpow (integral_nonneg fun _ => zero_le_one) hLen (sub_nonneg.mpr hθ₁))
    (Real.rpow_nonneg (integral_nonneg fun _ => zero_le_one) _)
    (Real.rpow_nonneg (integral_nonneg hD₀) _)

set_option maxHeartbeats 7200000 in
theorem memLp_flowPartition_of_uniform_slice {T : ℝ} (hT : 0 < T)
    (s t : Icc (0:ℝ) T) (μ : Measure Space) [SFinite μ] {v Y : SpaceTime → Space}
    (hv : ContDiffOn ℝ ∞ v (Icc (0:ℝ) T ×ˢ univ))
    (hY : ContDiffOn ℝ ∞ Y (Icc (0:ℝ) T ×ˢ univ))
    {n : ℕ} (c : OrderedFinpartition n) (B : ℝ) :
    let W := uIcc (s:ℝ) (t:ℝ)
    let F (z : SpaceTime) := c.compAlongOrderedFinpartition
      (iteratedFDeriv ℝ c.length (fun x => v (z.1,x)) (Y z))
      (fun i => iteratedFDeriv ℝ (c.partSize i) (fun x => Y (z.1,x)) z.2)
    (∀ u ∈ W, MemLp (fun x => F (u,x)) 2 μ ∧ lpNorm (fun x => F (u,x)) 2 μ ≤ B) →
    MemLp F 2 ((volume.restrict W).prod μ) := by
  intro W F hSlice
  let I := Ico (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let ν := (volume : Measure ℝ).restrict W
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_uIcc.measure_ne_top
  let lift (z : SpaceTime) : SpaceTime := (z.1,Y z)
  have hSub : S ⊆ Icc 0 T ×ˢ (univ : Set Space) :=
    fun z hz => ⟨Ico_subset_Icc_self hz.1,hz.2⟩
  have hvI := hv.mono hSub
  have hYI := hY.mono hSub
  have hG : ContinuousOn (fun z => iteratedFDeriv ℝ c.length (fun x => v (z.1,x)) (Y z)) S :=
    (Sobolev.contDiffOn_spatialSlice_iteratedFDeriv hvI c.length).continuousOn.comp
      (contDiffOn_fst.prodMk hYI).continuousOn (show MapsTo lift S S from fun _ hz => ⟨hz.1,mem_univ _⟩)
  have hJ : ContinuousOn (fun z i => iteratedFDeriv ℝ (c.partSize i) (fun x => Y (z.1,x)) z.2) S :=
    continuousOn_pi.mpr (fun i => (Sobolev.contDiffOn_spatialSlice_iteratedFDeriv hYI (c.partSize i)).continuousOn)
  have hF : ContinuousOn F S :=
    (c.compAlongOrderedFinpartitionL ℝ Space Space Space).continuous_uncurry_of_multilinear.comp_continuousOn
      (hG.prodMk hJ)
  have hFm : AEStronglyMeasurable F (ν.prod μ) := by
    have hw : ∀ᵐ u ∂ν, u ∈ W := ae_restrict_mem measurableSet_Icc
    have hClosed : W ⊆ Icc (0:ℝ) T := uIcc_subset_Icc s.property t.property
    have hInterior : ∀ᵐ u ∂ν, u ∈ I := by
      filter_upwards [hw,ν.ae_ne T] with u hu hne
      exact ⟨(hClosed hu).1,(hClosed hu).2.lt_of_ne hne⟩
    have hOn : ∀ᵐ z ∂ν.prod μ, z ∈ S :=
      (Measure.quasiMeasurePreserving_fst.ae hInterior).mono fun z hz => ⟨hz,mem_univ _⟩
    rw [← Measure.restrict_eq_self_of_ae_mem hOn]
    exact hF.aestronglyMeasurable (measurableSet_Ico.prod MeasurableSet.univ)
  apply EulerLpParameterIntegral.memLp_two_prod_of_uniform_slices ν μ F hFm B
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with u hu
  obtain ⟨hMem,hNorm⟩ := hSlice u hu
  rw [toReal_eLpNorm hMem.1]
  exact ⟨hMem,hNorm⟩

end ChaplyginBlowup.Acoustic
