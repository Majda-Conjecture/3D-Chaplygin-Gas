import ChaplyginBlowup.MollificationL2

/-! Approximation of a time trace requires only continuity of the spatial L² class at the specified time. The spacetime representative may be changed on a null set of times. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- At every continuity time of the spatial L² class, the actual joint space-time
mollification converges in the full spatial L² norm. The chosen measurable
representative need only agree with the continuous energy curve for almost every time. -/
private theorem trace_of_stronglyMeasurable {U : SpaceTime → E} (hm : StronglyMeasurable U)
    (hu : LocallyIntegrable U volume) {F : ℝ → Lp E 2 (volume : Measure Space)}
    (hF : ∀ᵐ s ∂volume, (fun x => U (s,x)) =ᵐ[volume] F s) {t : ℝ} (ht : ContinuousAt F t) :
    Tendsto (fun n => eLpNorm (fun x : Space => mollify (smoothingKernel n) U (t,x)-F t x) 2 volume)
      atTop (𝓝 0) := by
  let g : C(Space,C(Space,Space)) :=
    (ContinuousMap.mk (fun p : Space × Space => p.2-p.1) (continuous_snd.sub continuous_fst)).curry
  have mp (y : Space) : MeasurePreserving (g y) volume volume := measurePreserving_sub_right volume y
  let A (y : SpaceTime) := Lp.compMeasurePreserving (g y.2) (mp y.2) (F (t-y.1))
  have ht' : Tendsto (fun y : SpaceTime => t-y.1) (𝓝 0) (𝓝 t) := by
    simpa using (show Continuous (fun y : SpaceTime => t-y.1) from continuous_const.sub continuous_fst).tendsto 0
  have hFt : ContinuousAt (fun y : SpaceTime => F (t-y.1)) 0 := by
    change Tendsto (fun y : SpaceTime => F (t-y.1)) (𝓝 0) (𝓝 (F (t-0)))
    simpa only [Function.comp_def,sub_zero] using ht.tendsto.comp ht'
  have hA : ContinuousAt A 0 :=
    hFt.compMeasurePreservingLp (g.continuous.comp continuous_snd).continuousAt (fun y => mp y.2) (by norm_num)
  have h0 : A 0 = F t := by
    change Lp.compMeasurePreserving (g 0) (mp 0) (F (t-0)) = F t
    rw [sub_zero]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (F t) (mp 0)] with x hx
    simpa only [Function.comp_apply,show g 0 x = x from sub_zero x] using hx
  have hlim : Tendsto (fun y : SpaceTime => ‖A y-F t‖ₑ) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.sub_apply,h0,sub_self,enorm_zero] using (hA.sub (continuousAt_const (y := F t))).enorm.tendsto
  let f := (Lp.memLp (F t)).1.mk (F t)
  have fe : (⇑(F t)) =ᵐ[volume] f := (Lp.memLp (F t)).1.ae_eq_mk
  let K := fun p : Space × SpaceTime => U (t-p.2.1,p.1-p.2.2)-f p.1
  have mk : StronglyMeasurable K := (hm.comp_measurable
    ((measurable_const.sub measurable_snd.fst).prodMk (measurable_fst.sub measurable_snd.snd))).sub
      ((Lp.memLp (F t)).1.stronglyMeasurable_mk.comp_measurable measurable_fst)
  have hs : ∀ᵐ y : SpaceTime ∂volume, (fun x => U (t-y.1,x)) =ᵐ[volume] F (t-y.1) :=
    Measure.quasiMeasurePreserving_fst.ae ((quasiMeasurePreserving_sub_left_of_right_invariant volume t).ae hF)
  have normEq : ∀ᵐ y : SpaceTime ∂volume, eLpNorm (fun x => K (x,y)) 2 volume = ‖A y-F t‖ₑ := by
    filter_upwards [hs] with y hy
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    filter_upwards [(mp y.2).quasiMeasurePreserving.ae hy,Lp.coeFn_compMeasurePreserving (F (t-y.1)) (mp y.2),
      Lp.coeFn_sub (A y) (F t),fe] with x hx ha he hf
    change U (t-y.1,x-y.2) = F (t-y.1) (x-y.2) at hx
    change A y x = F (t-y.1) (x-y.2) at ha
    change U (t-y.1,x-y.2)-f x = (A y-F t) x
    rw [hx,← ha,← hf,he]
    rfl
  have J (n : ℕ) : eLpNorm (fun x => mollify (smoothingKernel n) U (t,x)-F t x) 2 volume =
      eLpNorm (fun x => ∫ y, K (x,y) ∂bumpMeasure (smoothingBump n)) 2 volume := by
    apply eLpNorm_congr_ae
    filter_upwards [fe] with x hx
    change mollify (smoothingKernel n) U (t,x)-F t x = ∫ y, U ((t,x)-y)-f x ∂bumpMeasure (smoothingBump n)
    rw [hx,smoothingKernel,mollify_as_average,integral_sub (bump_integrable_translate (smoothingBump n) hu (t,x)) (integrable_const _)]
    simp
  apply tendsto_order.2
  refine ⟨fun k hk => (not_lt_of_ge (bot_le : (0:ℝ≥0∞) ≤ k) hk).elim,?_⟩
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ((tendsto_order.mp hlim).2 a ha)
  filter_upwards [(tendsto_order.mp smoothingRadius_zero).2 r hr] with n hn
  apply lt_of_le_of_lt _ hab
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2:ℝ))).mp
  rw [J]
  simp only [ENNReal.rpow_two]
  apply (average_l2_sq_le (ν := bumpMeasure (smoothingBump n)) K mk.aestronglyMeasurable).trans
  have heq : ∀ᵐ y ∂bumpMeasure (smoothingBump n), eLpNorm (fun x => K (x,y)) 2 volume = ‖A y-F t‖ₑ :=
    (withDensity_absolutelyContinuous volume _).ae_le normEq
  calc
    _ ≤ ∫⁻ _ : SpaceTime, a^2 ∂bumpMeasure (smoothingBump n) := by
      apply lintegral_mono_ae
      filter_upwards [heq,ae_bump_ball (smoothingBump n)] with y he hy
      rw [he]
      exact pow_le_pow_left' (hball (show y ∈ ball (0:SpaceTime) r by simpa only [mem_ball,dist_zero_right] using hy.trans hn)).le 2
    _ = _ := by simp

/-- Local integrability and the a.e. agreement of time slices suffice. -/
theorem mollified_energy_trace_l2_zero {U : SpaceTime → E} (hu : LocallyIntegrable U volume)
    {F : ℝ → Lp E 2 (volume : Measure Space)}
    (hF : ∀ᵐ s ∂volume, (fun x => U (s,x)) =ᵐ[volume] F s) {t : ℝ} (ht : ContinuousAt F t) :
    Tendsto (fun n => eLpNorm (fun x : Space => mollify (smoothingKernel n) U (t,x)-F t x) 2 volume)
      atTop (𝓝 0) := by
  let V := hu.aestronglyMeasurable.mk U
  have he : U =ᵐ[volume] V := hu.aestronglyMeasurable.ae_eq_mk
  have hslice : ∀ᵐ t ∂volume, (fun x => V (t,x)) =ᵐ[volume] F t := by
    filter_upwards [Measure.ae_ae_of_ae_prod he,hF] with s hs hf
    have hs' : (fun x => U (s,x)) =ᵐ[volume] (fun x => V (s,x)) := hs
    exact hs'.symm.trans hf
  simp_rw [mollify_congr_ae _ he]
  exact trace_of_stronglyMeasurable hu.aestronglyMeasurable.stronglyMeasurable_mk (hu.congr he) hslice ht

/-- For a time slab, extend the field by zero. At each interior continuity time
its mollified trace converges to the original space L² class. -/
theorem mollified_energy_trace_on {I : Set ℝ} (hI : MeasurableSet I) {U : SpaceTime → E}
    (hu : LocallyIntegrable ((I ×ˢ (univ : Set Space)).indicator U) volume)
    {F : ℝ → Lp E 2 (volume : Measure Space)}
    (hF : ∀ᵐ s ∂volume.restrict I, (fun x => U (s,x)) =ᵐ[volume] F s)
    {t : ℝ} (hnear : I ∈ 𝓝 t) (ht : ContinuousWithinAt F I t) :
    Tendsto (fun n => eLpNorm (fun x : Space =>
      mollify (smoothingKernel n) ((I ×ˢ (univ : Set Space)).indicator U) (t,x)-F t x) 2 volume)
      atTop (𝓝 0) := by
  let V := (I ×ˢ (univ : Set Space)).indicator U
  let G := I.indicator F
  have hg : ∀ᵐ s ∂volume, (fun x => V (s,x)) =ᵐ[volume] G s := by
    filter_upwards [(ae_restrict_iff' hI).mp hF] with s hs
    by_cases hi : s ∈ I
    · simpa [V,G,hi] using hs hi
    · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := (volume : Measure Space))] with x hx
      have hn : (s,x) ∉ I ×ˢ (univ : Set Space) := fun h => hi h.1
      change (I ×ˢ (univ : Set Space)).indicator U (s,x) = I.indicator F s x
      rw [Set.indicator_of_notMem hn,Set.indicator_of_notMem hi]
      exact hx.symm
  have he : G =ᶠ[𝓝 t] F := by
    filter_upwards [hnear] with s hs
    exact Set.indicator_of_mem hs F
  have hc : ContinuousAt G t := (ht.continuousAt hnear).congr_of_eventuallyEq he
  simpa only [he.eq_of_nhds] using mollified_energy_trace_l2_zero hu hg hc

end ChaplyginBlowup.Acoustic
