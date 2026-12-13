import ChaplyginBlowup.OrdinaryMollifierBound
import ChaplyginBlowup.AcousticTail
import ChaplyginBlowup.AcousticSources

/-! Omit times at which the spatial L² norm is large to approximate the source in L¹ₜL²ₓ. The original norm also gives local integrability. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {E : Type*} [NormedAddCommGroup E]

theorem ordinary_locallyIntegrable {u : SpaceTime → E} (hm : AEStronglyMeasurable u volume)
    (h : ordinaryNorm volume u ≠ ⊤) : LocallyIntegrable u volume := by
  intro z
  let S := closedBall (0 : Space) (‖z.2‖+1)
  let s : Set SpaceTime := Prod.snd ⁻¹' S
  have ms : MeasurableSet s := measurableSet_closedBall.preimage measurable_snd
  let g := S.indicator (fun _ => (1:ℝ))
  let p (w : SpaceTime) := g w.2
  have mp : AEStronglyMeasurable p volume :=
    ((measurable_const.indicator measurableSet_closedBall).comp measurable_snd).aestronglyMeasurable
  have hpk : peakNorm volume p < ⊤ := by
    apply (essSup_le_of_ae_le (eLpNorm g 2 volume) (Eventually.of_forall (fun _ => le_rfl))).trans_lt
    dsimp only [g]
    rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by norm_num)]
    exact ENNReal.mul_lt_top enorm_ne_top.lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne)
  have hpair := ordinary_pairing volume mp hm.norm
  have e : ordinaryNorm volume (fun w => ‖u w‖) = ordinaryNorm volume u := by simp only [ordinaryNorm,eLpNorm_norm]
  rw [e] at hpair
  have hl : Integrable (s.indicator u) volume := by
    refine ⟨hm.indicator ms,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    apply lt_of_le_of_lt _ (hpair.trans_lt (ENNReal.mul_lt_top hpk h.lt_top))
    apply lintegral_mono
    intro w
    by_cases hw : w.2 ∈ S <;> simp [s,p,g,hw]
  refine ⟨s,continuous_snd.continuousAt.preimage_mem_nhds ?_,(integrable_indicator_iff ms).mp hl⟩
  apply closedBall_mem_nhds_of_mem
  simp [mem_ball]

def timeTrunc (m : ℕ) (u : SpaceTime → E) : SpaceTime → E :=
  (Prod.fst ⁻¹' {t : ℝ | eLpNorm (fun x => u (t,x)) 2 volume ≤ (m:ℝ≥0∞)}).indicator u

theorem timeTrunc_meas (m : ℕ) {u : SpaceTime → E} (hm : StronglyMeasurable u) : StronglyMeasurable (timeTrunc m u) :=
  hm.indicator ((measurableSet_le (slice_l2_measurable hm volume) measurable_const).preimage measurable_fst)

theorem timeTrunc_memLp (m : ℕ) {u : SpaceTime → E} (hm : StronglyMeasurable u) (h : ordinaryNorm volume u ≠ ⊤) :
    MemLp (timeTrunc m u) 2 volume := by
  let N (t : ℝ) := eLpNorm (fun x => u (t,x)) 2 volume
  let P := timeTrunc m u
  have hP := timeTrunc_meas m hm
  refine ⟨hP.aestronglyMeasurable,?_⟩
  have eqn : (eLpNorm P 2 volume)^2 = ∫⁻ t, (eLpNorm (fun x => P (t,x)) 2 volume)^2 := by
    rw [l2_square_integral]
    simp_rw [l2_square_integral]
    exact lintegral_prod _ (hP.enorm.pow_const (2:ℕ)).aemeasurable
  have bnd (t : ℝ) : (eLpNorm (fun x => P (t,x)) 2 volume)^2 ≤ (m:ℝ≥0∞)*N t := by
    by_cases ht : N t ≤ m
    · have e : (fun x => P (t,x)) = (fun x => u (t,x))  := by
        funext x
        change ((Prod.fst ⁻¹' {q : ℝ | N q ≤ m} : Set SpaceTime).indicator u) (t,x) = _
        exact indicator_of_mem (show (t,x) ∈ _ from ht) u
      rw [e,pow_two]
      exact mul_le_mul_left ht _
    · have e : (fun x => P (t,x)) = 0  := by
        funext x
        change ((Prod.fst ⁻¹' {q : ℝ | N q ≤ m} : Set SpaceTime).indicator u) (t,x) = 0
        exact indicator_of_notMem (show (t,x) ∉ _ from ht) u
      rw [e,eLpNorm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact zero_le
  have hi : (eLpNorm P 2 volume)^2 < ⊤ := by
    rw [eqn]
    refine (lintegral_mono bnd).trans_lt ?_
    rw [lintegral_const_mul _ (slice_l2_measurable hm volume)]
    exact ENNReal.mul_lt_top (by finiteness) h.lt_top
  by_contra! hne
  have he : eLpNorm P 2 volume = ⊤ := top_unique hne
  simpa [he] using hi

theorem timeTrunc_ordinary_zero {u : SpaceTime → E} (hm : StronglyMeasurable u) (h : ordinaryNorm volume u ≠ ⊤) :
    Tendsto (fun m => ordinaryNorm volume (u-timeTrunc m u)) atTop (𝓝 0) := by
  let N (t : ℝ) := eLpNorm (fun x => u (t,x)) 2 volume
  have hb : ∀ᵐ t ∂volume, N t < ⊤ := ae_lt_top' (slice_l2_measurable hm volume).aemeasurable h
  apply ordinary_vanish_dominated (D := u) (fun m => (hm.sub (timeTrunc_meas m hm)).aestronglyMeasurable) hm.aestronglyMeasurable h
  · intro m
    exact Eventually.of_forall fun w => by
      by_cases e : N w.1 ≤ m <;> simp [timeTrunc,show eLpNorm (fun x => u (w.1,x)) 2 volume = N w.1 from rfl,e]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb] with w hw
    obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt hw.ne
    filter_upwards [eventually_ge_atTop m] with n hn
    have he : N w.1 ≤ (n:ℝ≥0∞) := hm.le.trans (by exact_mod_cast hn)
    simp [timeTrunc,show eLpNorm (fun x => u (w.1,x)) 2 volume = N w.1 from rfl,he]

end ChaplyginBlowup.Acoustic
