import ChaplyginBlowup.OrdinaryMollifierBound
import ChaplyginBlowup.DyadicSmoothingGeometry

/-! Convolution with a fixed spacetime mollifier gives an L² trace at every time for each input of finite L¹ₜL²ₓ norm. -/
noncomputable section

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ENNReal ContDiff Convolution

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The constant is allowed to depend on the fixed smoothing radius. The estimate
holds at every time and for any spacetime representative of the input. -/
theorem mollify_slice_bound (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {u : SpaceTime → E}, AEStronglyMeasurable u volume →
      ∀ t : ℝ, eLpNorm (fun x => mollify (smoothingKernel n) u (t,x)) 2 volume ≤ C * ordinaryNorm volume u := by
  let S := closedBall (0 : Space) (smoothingRadius n)
  let M := kernelHeight / (smoothingRadius n)^4
  let P := S.indicator (fun _ => ENNReal.ofReal M)
  refine ⟨ENNReal.ofReal M * volume S, ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne, ?_⟩
  intro u hm t
  let v := hm.mk u
  have hv : StronglyMeasurable v := hm.stronglyMeasurable_mk
  have he : u =ᵐ[volume] v := hm.ae_eq_mk
  rw [mollify_congr_ae _ he, ordinaryNorm_congr he]
  let N (s : ℝ) := eLpNorm (fun x => v (s,x)) 2 volume
  let F (z : Space × SpaceTime) := smoothingKernel n z.2 • v (t-z.2.1,z.1-z.2.2)
  have hκ := (smoothingKernel_properties n).1.continuous
  have hF : StronglyMeasurable F := (hκ.comp continuous_snd).stronglyMeasurable.smul
    (hv.comp_measurable ((measurable_const.sub measurable_snd.fst).prodMk (measurable_fst.sub measurable_snd.snd)))
  have eqn (y : SpaceTime) : eLpNorm (fun x => F (x,y)) 2 volume =
      ENNReal.ofReal (smoothingKernel n y) * N (t-y.1) := by
    let f (x : Space) := v (t-y.1,x)
    have hf : StronglyMeasurable f := hv.comp_measurable (measurable_const.prodMk measurable_id)
    change eLpNorm (smoothingKernel n y • (f ∘ fun x : Space => x-y.2)) 2 volume = _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg ((smoothingKernel_properties n).2.2.1 y),
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_sub_right volume y.2)]
  have havg (x : Space) : mollify (smoothingKernel n) v (t,x) = ∫ y, F (x,y) := by
    rw [mollify_eq_kernel_first, convolution_def]
    rfl
  have hN : Measurable N := slice_l2_measurable hv volume
  have hP : Measurable P := measurable_const.indicator measurableSet_closedBall
  have hcontrol (y : SpaceTime) : ENNReal.ofReal (smoothingKernel n y) ≤ P y.2 := by
    by_cases hy : y.2 ∈ S
    · simp only [P, indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (smoothingKernel_height n y)
    · simp only [P, indicator_of_notMem hy]
      have hz : smoothingKernel n y = 0 := by
        by_contra hn
        have hs : y ∈ tsupport (smoothingKernel n) := subset_tsupport _ hn
        rw [(smoothingKernel_properties n).2.2.2.2, mem_closedBall, dist_zero_right] at hs
        apply hy
        simpa only [S, mem_closedBall, dist_zero_right] using (norm_snd_le y).trans hs
      simp only [hz, ENNReal.ofReal_zero, le_refl]
  have htN : Measurable (fun s => N (t-s)) := hN.comp (measurable_const.sub measurable_id)
  simp_rw [havg]
  calc
    _ ≤ ∫⁻ y, eLpNorm (fun x => F (x,y)) 2 volume := average_l2_le F hF
    _ ≤ ∫⁻ y : SpaceTime, N (t-y.1) * P y.2 := by
      apply lintegral_mono
      intro y
      change eLpNorm (fun x => F (x,y)) 2 volume ≤ N (t-y.1) * P y.2
      rw [eqn, mul_comm (ENNReal.ofReal (smoothingKernel n y))]
      exact mul_le_mul_right (hcontrol y) _
    _ = (∫⁻ s : ℝ, N (t-s)) * (∫⁻ x : Space, P x) :=
      lintegral_prod_mul htN.aemeasurable hP.aemeasurable
    _ = (ENNReal.ofReal M * volume S) * ordinaryNorm volume v := by
      have ht : (∫⁻ s : ℝ, N (t-s)) = ∫⁻ s : ℝ, N s :=
        ((volume : Measure ℝ).measurePreserving_sub_left t).lintegral_comp hN
      have hpvol : (∫⁻ x : Space, P x) = ENNReal.ofReal M * volume S :=
        lintegral_indicator_const measurableSet_closedBall _
      rw [ht,hpvol]
      exact mul_comm _ _

end ChaplyginBlowup.Acoustic
