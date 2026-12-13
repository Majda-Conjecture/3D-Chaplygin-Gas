import ChaplyginBlowup.AcousticWeakSpatialConvolutionL1
import ChaplyginBlowup.TimeAbsoluteContinuitySpatialIntegral

/-! Actual integrable cutoff fields give absolutely continuous time
primitives for every pure spatial kernel and each of its test derivatives. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

private theorem integrable_reflectedPair_of_integrable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {τ : Measure ℝ} {F : SpaceTime → E}
    (hF : Integrable F (τ.prod volume)) {k : Space → E} (hk : Continuous k) (hK : HasCompactSupport k)
    (x : Space) : Integrable (fun z : SpaceTime => ⟪F z,k (x-z.2)⟫) (τ.prod volume) := by
  obtain ⟨C,hC⟩ := hK.isCompact.exists_bound_of_continuousOn hk.continuousOn
  let M := max C 0
  have hB (y : Space) : ‖k y‖ ≤ M := by
    by_cases h : y ∈ tsupport k
    · exact (hC y h).trans (le_max_left ..)
    · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
      exact le_max_right ..
  have hm : AEStronglyMeasurable (fun z : SpaceTime => k (x-z.2)) (τ.prod volume) :=
    (hk.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable
  apply (hF.norm.mul_const M).mono' (hF.aestronglyMeasurable.inner (𝕜 := ℝ) hm)
  exact Eventually.of_forall fun z =>
    (norm_inner_le_norm (F z) (k (x-z.2))).trans (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))

private theorem integrable_reflectedScalar_of_integrable {τ : Measure ℝ} {F : SpaceTime → ℝ}
    (hF : Integrable F (τ.prod volume)) (κ : ScalarTest) (x : Space) :
    Integrable (fun z : SpaceTime => κ (x-z.2)*F z) (τ.prod volume) := by
  simpa only [Real.inner_apply,mul_comm] using
    (integrable_reflectedPair_of_integrable hF κ.continuous κ.hasCompactSupport x)

/-- After the spatial cutoff, a kernel sample of the original weak equation
has precisely the actual integrable source and flux rate on the closed slab. -/
theorem WeakBalanceOn.spatialKernel_absolutelyContinuous {T : ℝ} (hT : 0 < T)
    {u b : SpaceTime → ℝ} {V : SpaceTime → Space} (h : WeakBalanceOn (Ioo 0 T) u V b)
    (U : Trace T ScalarL2)
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] traceToLp hT.le U t)
    (hu : Integrable u ((timeMeasure T).prod volume)) (hb : Integrable b ((timeMeasure T).prod volume))
    (hV : Integrable V ((timeMeasure T).prod volume)) (κ : ScalarTest) (x : Space) :
    let uκ (t : ℝ) := ∫ y, κ (x-y)*traceExtension hT.le U t y
    let rate (t : ℝ) := (∫ y, κ (x-y)*b (t,y)) + ∫ y, ⟪V (t,y),gradient κ (x-y)⟫
    Integrable rate (timeMeasure T) ∧
      AbsolutelyContinuousOnInterval uκ 0 T ∧
      (∀ᵐ t ∂timeMeasure T, HasDerivAt uκ (rate t) t) := by
  intro uκ rate
  have hκ : ContDiff ℝ 1 (κ : Space → ℝ) := κ.contDiff.of_le (by simp)
  have hg : Continuous (gradient κ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (hκ.continuous_fderiv (by simp))
  have hK : HasCompactSupport (gradient κ) := κ.hasCompactSupport.fderiv ℝ |>.comp_left (map_zero _)
  have hUκ := integrable_reflectedScalar_of_integrable hu κ x
  have hBκ := integrable_reflectedScalar_of_integrable hb κ x
  have hVκ := integrable_reflectedPair_of_integrable hV hg hK x
  have hRate : Integrable rate (timeMeasure T) := hBκ.integral_prod_left.add hVκ.integral_prod_left
  obtain ⟨hPrimitive,hDerivative⟩ :=
    h.spatial_convolution_timeCalculus_of_integrable hT U hU κ x hUκ hBκ hVκ
  have hI : IntervalIntegrable rate volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hRate
  refine ⟨hRate,absolutelyContinuousOnInterval_of_closed_scalar_primitive hT.le hI ?_,hDerivative⟩
  exact fun t ht => hPrimitive 0 (left_mem_Icc.mpr hT.le) t ht ht.1

end ChaplyginBlowup.Acoustic
