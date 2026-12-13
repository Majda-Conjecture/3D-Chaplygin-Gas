import ChaplyginBlowup.AcousticCompactWorkFactors
import ChaplyginBlowup.AcousticEnergy

/-! The original first coefficient derivatives in the energy work are
represented on the closed slab by the continuous within derivatives. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem continuous_timeDerivativeWithin_slab {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {u : SpaceTime → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ 1 u S →
    ContinuousOn (fun z => fderivWithin ℝ u S z (1,0)) S ∧
    (∀ᵐ z ∂(timeMeasure T).prod volume,
      deriv (fun r => u (r,z.2)) z.1 = fderivWithin ℝ u S z (1,0)) := by
  intro S hu
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨(hu.continuousOn_fderivWithin hS (by simp)).clm_apply continuousOn_const,?_⟩
  have hτ : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
    change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), t ∈ Ioo 0 T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := (volume : Measure Space))).ae hτ]
    with z hz
  have hN : S ∈ 𝓝 z := by
    refine Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz,trivial⟩) ?_
    exact prod_mono Ioo_subset_Icc_self Subset.rfl
  have h := ((hu.differentiableOn (by simp)).differentiableAt hN).hasFDerivAt
  have hγ : HasDerivAt (fun r : ℝ => (r,z.2)) (1,0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact (h.comp_hasDerivAt z.1 hγ).deriv.trans (congrArg (fun L : SpaceTime →L[ℝ] E => L (1,0))
    (fderivWithin_of_mem_nhds hN).symm)

/-- The exact time-coefficient work of the smooth spatial cutoff has an
integral on the original slab. Derivatives at a time endpoint are used
only through their continuous within representatives. -/
theorem integrable_mollified_coefficientRate {T : ℝ} (hT : 0 < T)
    {c p : SpaceTime → ℝ} {v q : SpaceTime → Space} {K : Set Space} (hK : IsCompact K)
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0) (hp : Continuous p) (hq : Continuous q)
    (hps : ∀ t ∈ Icc 0 T, ∀ x ∉ K, p (t,x) = 0)
    (hqs : ∀ t ∈ Icc 0 T, ∀ x ∉ K, q (t,x) = 0) :
    Integrable (fun z : SpaceTime => coefficientRate (c z) (deriv (fun r => c (r,z.2)) z.1)
      (deriv (fun r => v (r,z.2)) z.1) (q z) (p z)) ((timeMeasure T).prod volume) := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let dc (z : SpaceTime) := fderivWithin ℝ c S z (1,0)
  let dv (z : SpaceTime) := fderivWithin ℝ v S z (1,0)
  let W (z : SpaceTime) := coefficientRate (c z) (dc z) (dv z) (q z) (p z)
  obtain ⟨hdc,hec⟩ := continuous_timeDerivativeWithin_slab hT hc
  obtain ⟨hdv,hev⟩ := continuous_timeDerivativeWithin_slab hT hv
  have hn' : ∀ z ∈ S, c z ≠ 0 := fun z hz => hn z.1 hz.1 z.2
  have hW : ContinuousOn W S := by
    unfold W coefficientRate
    exact continuousOn_const.mul
      ((((hdc.div (hc.continuousOn.pow 2) (fun z hz => pow_ne_zero 2 (hn' z hz))).neg.mul
        (hq.continuousOn.norm.pow 2)).add
          (((continuousOn_const.mul (hc.continuousOn.pow 2)).mul hdc).mul (hp.continuousOn.pow 2))).sub
        ((continuousOn_const.mul hp.continuousOn).mul (hdv.inner hq.continuousOn)))
  have hWS (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : W (t,x) = 0 := by
    simp [W,coefficientRate,hps t ht x hx,hqs t ht x hx]
  obtain ⟨C,_,hBound⟩ := exists_ae_bound_of_continuousOn_common_support hK hW hWS
  have hIndicator : Integrable (K.indicator (fun _ : Space => (1:ℝ))) (volume : Measure Space) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hBoundInt : Integrable (fun z : SpaceTime => C * K.indicator (fun _ : Space => (1:ℝ)) z.2)
      ((timeMeasure T).prod volume) := (integrable_const C).mul_prod hIndicator
  have hI := hBoundInt.mono' (aestronglyMeasurable_timeMeasure_prod_of_continuousOn hW) hBound
  apply hI.congr
  filter_upwards [hec,hev] with z hzc hzv
  change coefficientRate (c z) (dc z) (dv z) (q z) (p z) = _
  rw [hzc,hzv]

end ChaplyginBlowup.Acoustic
