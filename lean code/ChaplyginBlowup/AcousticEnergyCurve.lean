import ChaplyginBlowup.AcousticKineticNorm
import ChaplyginBlowup.AcousticMollifiable
import ChaplyginBlowup.MollifiedEnergyTrace

/-! Continuity of the energy field in L² gives a spacetime L² bound and strong convergence of the mollified traces at each interior time. -/
noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal Topology ContDiff

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

abbrev EnergySpace := Lp (WithLp 2 (ℝ × Space)) 2 (volume : Measure Space)

def Variables.kineticSliceNorm (U : Variables ℝ) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => U.kinetic (t,x)) 2 volume

theorem kineticSliceNorm_eq_of_ae {U : Variables ℝ} {t : ℝ} {F : EnergySpace}
    (hF : (fun x => U.kineticPair (t,x)) =ᵐ[volume] F) : U.kineticSliceNorm t = ‖F‖ₑ := by
  change eLpNorm (fun x => U.kinetic (t,x)) 2 volume = ‖F‖ₑ
  rw [Lp.enorm_def, ← eLpNorm_congr_ae hF, U.kineticPair_l2]

theorem kineticSliceNorm_continuousOn {I : Set ℝ} {U : Variables ℝ} {F : ℝ → EnergySpace}
    (hcont : ContinuousOn F I) (hF : ∀ t ∈ I, (fun x => U.kineticPair (t,x)) =ᵐ[volume] F t) :
    ContinuousOn U.kineticSliceNorm I :=
  hcont.enorm.congr (fun t ht => kineticSliceNorm_eq_of_ae (hF t ht))

theorem extend_kineticPair (U : Variables ℝ) (I : Set ℝ) :
    (U.extend I).kineticPair = (I ×ˢ (univ : Set Space)).indicator U.kineticPair := by
  funext z
  by_cases hz : z.1 ∈ I
  · simp [Variables.kineticPair,Variables.extend,extendTime,hz]
  · change energyPairMap (extendTime I U.p z,extendTime I U.q z) = _
    rw [indicator_of_notMem (show z ∉ I ×ˢ (univ : Set Space) from fun h => hz h.1)]
    simp [extendTime,hz,Prod.mk_zero_zero]

theorem energyCurve_integrable {I : Set ℝ} (hI : IsCompact I) [IsFiniteMeasure ((volume : Measure ℝ).restrict I)]
    {U : Variables ℝ} (hU : U.Sobolev (volume.restrict I)) {F : ℝ → EnergySpace}
    (hcont : ContinuousOn F I) (hF : ∀ t ∈ I, (fun x => U.kineticPair (t,x)) =ᵐ[volume] F t) :
    ordinaryNorm (volume.restrict I) U.kinetic ≠ ⊤ ∧ MemLp (U.extend I).kineticPair 2 volume := by
  let τ := (volume : Measure ℝ).restrict I
  obtain ⟨M,hM⟩ := hI.exists_bound_of_continuousOn hcont
  let N := ENNReal.ofReal M
  have hN (t : ℝ) (ht : t ∈ I) : U.kineticSliceNorm t ≤ N := by
    rw [kineticSliceNorm_eq_of_ae (hF t ht), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM t ht)
  have htop : N ≠ ⊤ := ENNReal.ofReal_ne_top
  have htime : ∀ᵐ t ∂τ, t ∈ I := ae_restrict_mem hI.measurableSet
  constructor
  · apply ne_top_of_le_ne_top (ENNReal.mul_ne_top htop (measure_ne_top τ univ))
    rw [← lintegral_const (μ := τ)]
    exact lintegral_mono_ae (htime.mono hN)
  · have hm : AEStronglyMeasurable U.kineticPair (τ.prod volume) :=
      energyPairMap.continuous.comp_aestronglyMeasurable (hU.p_meas.prodMk hU.q_meas)
    have hon : MemLp U.kineticPair 2 (τ.prod volume) := by
      refine ⟨hm,lt_top_iff_ne_top.mpr ?_⟩
      have hsq : (eLpNorm U.kineticPair 2 (τ.prod volume))^2 ≤ N^2 * τ univ := by
        rw [l2_square_integral, lintegral_prod _ (hm.enorm.pow_const (2:ℕ)), ← lintegral_const (μ := τ)]
        apply lintegral_mono_ae
        filter_upwards [htime] with t ht
        rw [← l2_square_integral,U.kineticPair_l2]
        exact pow_le_pow_left' (hN t ht) _
      intro he
      rw [he, show (⊤ : ℝ≥0∞)^2 = ⊤ by simp] at hsq
      exact (not_le_of_gt (ENNReal.mul_lt_top (ENNReal.pow_lt_top htop.lt_top) (measure_lt_top _ _))) hsq
    rw [extend_kineticPair, memLp_indicator_iff_restrict (hI.measurableSet.prod MeasurableSet.univ)]
    change MemLp U.kineticPair 2 (((volume : Measure ℝ).prod (volume : Measure Space)).restrict
      (I ×ˢ (univ : Set Space)))
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact hon

theorem kineticPair_memLp_imp_prod {U : Variables ℝ} (hU : MemLp U.kineticPair 2 volume) :
    MemLp (fun z => (U.p z,U.q z)) 2 volume := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toContinuousLinearMap
  exact L.lipschitz.comp_memLp L.map_zero hU

theorem Variables.Mollifiable.kineticPair_mollify {U : Variables ℝ} (hi : U.Mollifiable)
    (hU : U.Sobolev volume) (hW : LocallyIntegrable (fun z => (U.p z,U.q z)) volume) (n : ℕ) :
    (U.mollified n).kineticPair = mollify (smoothingKernel n) U.kineticPair := by
  funext z
  let κ := smoothingKernel n
  obtain ⟨hκ,hK,_⟩ := smoothingKernel_properties n
  change energyPairMap (mollify κ U.p z,(U.mollified n).q z) =
    mollify κ (fun w => energyPairMap (U.p w,U.q w)) z
  rw [hi.mollified_q hU n z, mollify_const_map energyPairMap hκ.continuous hK hW z]
  congr 1
  exact Prod.ext (mollify_const_map (fst ℝ ℝ Space) hκ.continuous hK hW z)
    (mollify_const_map (snd ℝ ℝ Space) hκ.continuous hK hW z)

theorem Variables.Mollifiable.kineticSliceNorm_mollified_limit {I : Set ℝ} (hI : MeasurableSet I)
    {U : Variables ℝ} (hi : (U.extend I).Mollifiable) (hU : U.Sobolev (volume.restrict I))
    (hW : MemLp (U.extend I).kineticPair 2 volume) {F : ℝ → EnergySpace}
    (hF : ∀ s ∈ I, (fun x => U.kineticPair (s,x)) =ᵐ[volume] F s) {t : ℝ}
    (ht : I ∈ 𝓝 t) (hcont : ContinuousWithinAt F I t) :
    Tendsto (fun n => ((U.extend I).mollified n).kineticSliceNorm t) atTop (𝓝 (U.kineticSliceNorm t)) := by
  let V := U.extend I
  let P (n : ℕ) (x : Space) := (V.mollified n).kineticPair (t,x)
  have he := hi.kineticPair_mollify (hU.extend_time hI) ((kineticPair_memLp_imp_prod hW).locallyIntegrable (by norm_num))
  have hw (n : ℕ) : MemLp (P n) 2 volume := by
    have ho : MemLp (fun x => (V.mollified n).p (t,x)) 2 volume := (hi.mollified_trace (hU.extend_time hI) n t).1
    obtain ⟨g,hg,_⟩ := (hi.mollified_trace (hU.extend_time hI) n t).2
    have hq := (memLp_congr_ae hg).mpr (Lp.memLp g.val)
    have hpq : MemLp (fun x => ((V.mollified n).p (t,x),(V.mollified n).q (t,x))) 2 volume := by
      refine (ho.norm.add hq.norm).mono' (ho.1.prodMk hq.1) (Eventually.of_forall fun x => ?_)
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact energyPairMap.lipschitz.comp_memLp energyPairMap.map_zero hpq
  have hf : ∀ᵐ s ∂volume.restrict I, (fun x => U.kineticPair (s,x)) =ᵐ[volume] F s :=
    (ae_restrict_mem hI).mono hF
  have hJ := mollified_energy_trace_on hI (U := U.kineticPair)
    ((extend_kineticPair U I) ▸ hW.locallyIntegrable (by norm_num)) hf ht hcont
  have hJ' : Tendsto (fun n => eLpNorm (P n - (F t : Space → WithLp 2 (ℝ × Space))) 2 volume) atTop (𝓝 0) := by
    apply hJ.congr
    intro n
    apply eLpNorm_congr_ae
    apply Eventually.of_forall
    intro x
    change _ - F t x = ((U.extend I).mollified n).kineticPair (t,x) - F t x
    rw [he n,extend_kineticPair]
  have hlp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' P hw (F t) (Lp.memLp (F t))).mpr hJ'
  rw [Lp.toLp_coeFn] at hlp
  have hn := (hlp.enorm : Tendsto (fun n => ‖(hw n).toLp (P n)‖ₑ) atTop (𝓝 ‖F t‖ₑ))
  rw [kineticSliceNorm_eq_of_ae (hF t (mem_of_mem_nhds ht))]
  simp_rw [Lp.enorm_toLp, P, Variables.kineticPair_l2] at hn
  exact hn

theorem Variables.Mollifiable.kineticSliceNorm_mollified_peak_finite {I K : Set ℝ} (hI : MeasurableSet I)
    {U : Variables ℝ} (hU : U.Sobolev (volume.restrict I)) (hi : (U.extend I).Mollifiable)
    (hW : MemLp (U.extend I).kineticPair 2 volume) (hfin : ordinaryNorm (volume.restrict I) U.kinetic ≠ ⊤)
    (n : ℕ) : (⨆ t : K, ((U.extend I).mollified n).kineticSliceNorm t) ≠ ⊤ := by
  let V := U.extend I
  have he : ordinaryNorm volume V.kineticPair = ordinaryNorm volume V.kinetic :=
    lintegral_congr (fun t => V.kineticPair_l2 volume t)
  have ho : ordinaryNorm volume V.kineticPair ≠ ⊤ := by
    rw [he, extend_kinetic, ordinaryNorm_time_indicator I hI]
    exact hfin
  obtain ⟨M,hM,hbound⟩ := mollify_slice_bound (E := WithLp 2 (ℝ × Space)) n
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hM ho)
  apply iSup_le
  intro t
  change eLpNorm (fun x => (V.mollified n).kinetic ((t : ℝ),x)) 2 volume ≤ _
  rw [← (V.mollified n).kineticPair_l2,
    hi.kineticPair_mollify (hU.extend_time hI) ((kineticPair_memLp_imp_prod hW).locallyIntegrable (by norm_num))]
  exact hbound hW.1 t

end ChaplyginBlowup.Acoustic
