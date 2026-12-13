import ChaplyginBlowup.FlowPropagatedIntegral
import ChaplyginBlowup.TimeSobolevTrace

/-! Strong time traces of an actual smooth spatial field from its uniform
slice energies. The pointwise time derivative is retained at both endpoints. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap Asymptotics
open scoped ENNReal Interval Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 5700000 in
theorem lpNorm_closedSlice_sub_le_of_rate {T B : ℝ} {F G : SpaceTime → E}
    (hG : ContinuousOn G (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hDer : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun r => F (r,x)) (G (t,x)) (Icc 0 T) t)
    (s t : Icc (0:ℝ) T)
    (hG₂ : ∀ r : Icc (0:ℝ) T, MemLp (fun x => G (r,x)) 2 volume)
    (hGbd : ∀ r ∈ uIcc (s:ℝ) (t:ℝ), lpNorm (fun x => G (r,x)) 2 volume ≤ B) :
    lpNorm (fun x => F (t,x)-F (s,x)) 2 volume ≤ B*|(t:ℝ)-(s:ℝ)| := by
  let I := Icc (0:ℝ) T
  let W := uIcc (s:ℝ) (t:ℝ)
  let μ := (volume : Measure ℝ).restrict W
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_uIcc.measure_ne_top
  have hSub : W ⊆ I := uIcc_subset_Icc s.property t.property
  have htime : ∀ᵐ r ∂μ, r ∈ W := ae_restrict_mem measurableSet_Icc
  have hMeas : AEStronglyMeasurable G (μ.prod volume) := by
    have hOn : ∀ᵐ z ∂μ.prod (volume : Measure Space), z ∈ I ×ˢ (univ : Set Space) :=
      (Measure.quasiMeasurePreserving_fst.ae htime).mono fun z hz => ⟨hSub hz,mem_univ _⟩
    rw [← Measure.restrict_eq_self_of_ae_mem hOn]
    exact hG.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hJoint : MemLp G 2 (μ.prod (volume : Measure Space)) := by
    apply EulerLpParameterIntegral.memLp_two_prod_of_uniform_slices μ volume G hMeas B
    filter_upwards [htime] with r hr
    have hm := hG₂ ⟨r,hSub hr⟩
    rw [toReal_eLpNorm hm.1]
    exact ⟨hm,hGbd r hr⟩
  have hFTC (x : Space) : (∫ r in (s:ℝ)..(t:ℝ), G (r,x)) = F (t,x)-F (s,x) := by
    have hCont : ContinuousOn (fun r => G (r,x)) W := hG.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hSub hr,mem_univ _⟩)
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (fun r hr => (hDer ⟨r,hSub hr⟩ x).continuousWithinAt.mono hSub) _ hCont.intervalIntegrable
    intro r hr
    have hrW : r ∈ W := ⟨hr.1.le,hr.2.le⟩
    exact ((hDer ⟨r,hSub hrW⟩ x).hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds hr.1 hr.2) hSub)).hasDerivWithinAt
  let P : SpaceTime → E →L[ℝ] E := fun _ => ContinuousLinearMap.id ℝ E
  have hP : AEStronglyMeasurable P (μ.prod (volume : Measure Space)) := aestronglyMeasurable_const
  have hNorm := (lpNorm_propagated_intervalIntegral (ν := volume) (s:ℝ) (t:ℝ)
    (K := 1) (by norm_num) hP (fun _ _ => ContinuousLinearMap.norm_id_le) hJoint).2
  change lpNorm (fun x => ∫ r in (s:ℝ)..(t:ℝ), G (r,x)) 2 volume ≤ _ at hNorm
  simp_rw [hFTC,one_mul] at hNorm
  refine hNorm.trans ?_
  have hVol : μ.real univ = |(t:ℝ)-(s:ℝ)| := by
    change ((volume.restrict W) univ).toReal = _
    rw [Measure.restrict_apply_univ]
    exact Real.volume_real_interval
  calc
    _ ≤ ∫ _r, B ∂μ := integral_mono_ae (integrable_lpNorm_slice hJoint) (integrable_const B)
      (htime.mono hGbd)
    _ = _ := by rw [integral_const,smul_eq_mul,hVol,mul_comm]

set_option maxHeartbeats 7500000 in
theorem exists_closedPhysicalL2TimeTrace {T B C : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (F G H : SpaceTime → E)
    (hG : ContinuousOn G (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hH : ContinuousOn H (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hDer : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun r => F (r,x)) (G (t,x)) (Icc 0 T) t)
    (hDerG : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun r => G (r,x)) (H (t,x)) (Icc 0 T) t)
    (hF₂ : ∀ t : Icc (0:ℝ) T, MemLp (fun x => F (t,x)) 2 volume)
    (hG₂ : ∀ t : Icc (0:ℝ) T, MemLp (fun x => G (t,x)) 2 volume ∧ lpNorm (fun x => G (t,x)) 2 volume ≤ B)
    (hH₂ : ∀ t : Icc (0:ℝ) T, MemLp (fun x => H (t,x)) 2 volume ∧ lpNorm (fun x => H (t,x)) 2 volume ≤ C) :
    ∃ U V : Trace T (Lp E 2 (volume : Measure Space)),
      (∀ t : Icc (0:ℝ) T, (U t : Space → E) =ᵐ[volume] fun x => F (t,x)) ∧
      (∀ t : Icc (0:ℝ) T, (V t : Space → E) =ᵐ[volume] fun x => G (t,x)) ∧
      ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT U) (V t) (Icc 0 T) t := by
  let I := Icc (0:ℝ) T
  let u (t : I) := (hF₂ t).toLp (fun x => F (t,x))
  let v (t : I) := (hG₂ t).1.toLp (fun x => G (t,x))
  have hLift {B : ℝ} (hB : 0 ≤ B) {f g : SpaceTime → E}
      (hg : ContinuousOn g (I ×ˢ (univ : Set Space)))
      (hd : ∀ (t : I) x, HasDerivWithinAt (fun r => f (r,x)) (g (t,x)) I t)
      (hf : ∀ t : I, MemLp (fun x => f (t,x)) 2 volume)
      (hb : ∀ t : I, MemLp (fun x => g (t,x)) 2 volume ∧ lpNorm (fun x => g (t,x)) 2 volume ≤ B) :
      Continuous (fun t : I => (hf t).toLp (fun x => f (t,x))) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨B,hB⟩) ?_).continuous
    intro t s
    rw [dist_eq_norm,← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm ((hf t).sub (hf s)).1]
    exact lpNorm_closedSlice_sub_le_of_rate hg hd s t (fun r => (hb r).1)
      (fun r hr => (hb ⟨r,uIcc_subset_Icc s.property t.property hr⟩).2)
  let U : Trace T (Lp E 2 (volume : Measure Space)) := ⟨u,hLift hB hG hDer hF₂ hG₂⟩
  let V : Trace T (Lp E 2 (volume : Measure Space)) := ⟨v,hLift hC hH hDerG (fun t => (hG₂ t).1) hH₂⟩
  refine ⟨U,V,fun t => (hF₂ t).coeFn_toLp,fun t => (hG₂ t).1.coeFn_toLp,?_⟩
  intro s
  apply hasDerivWithinAt_iff_isLittleO.mpr
  apply IsLittleO.of_bound
  intro ε hε
  have hmem : ∀ᶠ t : ℝ in 𝓝[I] (s:ℝ), t ∈ I := self_mem_nhdsWithin
  have hclose : ∀ᶠ t : ℝ in 𝓝[I] (s:ℝ), |t-(s:ℝ)| < ε/(C+1) := by
    have hpos : 0 < ε/(C+1) := div_pos hε (by linarith)
    have hball : Metric.ball (s:ℝ) (ε/(C+1)) ∈ 𝓝[I] (s:ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (s:ℝ) hpos)
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball,Real.dist_eq] using ht
  filter_upwards [hmem,hclose] with t ht hts
  let t' : I := ⟨t,ht⟩
  let R (z : SpaceTime) := F z-F (s,z.2)-(z.1-(s:ℝ)) • G (s,z.2)
  let D (z : SpaceTime) := G z-G (s,z.2)
  have hG_s : Continuous (fun z : SpaceTime => G (s,z.2)) := continuousOn_univ.mp
    (hG.comp (continuous_const.prodMk continuous_snd).continuousOn (fun z _ => ⟨s.property,mem_univ _⟩))
  have hD : ContinuousOn D (I ×ˢ (univ : Set Space)) := hG.sub hG_s.continuousOn
  have hRate (r : I) (x : Space) : HasDerivWithinAt (fun q => R (q,x)) (D (r,x)) I r := by
    change HasDerivWithinAt ((fun q : ℝ => F (q,x)-F (s,x)) - (fun q : ℝ => (q-(s:ℝ)) • G (s,x)))
      (G (r,x)-G (s,x)) (Icc 0 T) (r:ℝ)
    have hLin : HasDerivWithinAt (fun q : ℝ => (q-(s:ℝ)) • G (s,x)) (G (s,x)) (Icc 0 T) r := by
      simpa only [id_eq,one_smul] using (((hasDerivWithinAt_id (r:ℝ) (Icc 0 T)).sub_const (s:ℝ)).smul_const (G (s,x)))
    exact ((hDer r x).sub_const (F (s,x))).sub hLin
  have hBound (r : ℝ) (hr : r ∈ uIcc (s:ℝ) t) : lpNorm (fun x => D (r,x)) 2 volume ≤ C*|t-(s:ℝ)| := by
    have hrI := uIcc_subset_Icc s.property ht hr
    have h₀ := lpNorm_closedSlice_sub_le_of_rate hH hDerG s ⟨r,hrI⟩ (fun q => (hH₂ q).1)
      (fun q hq => (hH₂ ⟨q,uIcc_subset_Icc s.property hrI hq⟩).2)
    refine h₀.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rcases le_total (s:ℝ) t with hst | hts
    · rw [uIcc_of_le hst] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1),abs_of_nonneg (sub_nonneg.mpr hst)]
      exact sub_le_sub_right hr.2 _
    · rw [uIcc_of_ge hts] at hr
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2),abs_of_nonpos (sub_nonpos.mpr hts)]
      linarith only [hr.1]
  have hRem := lpNorm_closedSlice_sub_le_of_rate hD hRate s t'
    (fun r => (hG₂ r).1.sub (hG₂ s).1) hBound
  have hZero (x : Space) : R (s,x) = 0 := by simp [R]
  simp_rw [hZero,sub_zero] at hRem
  change ‖traceExtension hT U t - traceExtension hT U s - (t-(s:ℝ)) • V s‖ ≤ _
  simp only [traceExtension,projIcc_of_mem hT ht,projIcc_of_mem hT s.property]
  change ‖u t' - u s - (t-(s:ℝ)) • v s‖ ≤ ε*‖t-(s:ℝ)‖
  simp only [u,v,← MemLp.toLp_const_smul,← MemLp.toLp_sub,Lp.norm_toLp,Real.norm_eq_abs]
  rw [toReal_eLpNorm (((hF₂ t').sub (hF₂ s)).sub ((hG₂ s).1.const_smul (t-(s:ℝ)))).1]
  refine hRem.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hnear : |t-(s:ℝ)| * (C+1) < ε := (lt_div_iff₀ (by linarith : 0 < C+1)).mp hts
  nlinarith only [hnear,abs_nonneg (t-(s:ℝ))]

end ChaplyginBlowup.Acoustic
