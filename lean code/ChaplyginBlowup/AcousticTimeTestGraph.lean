import ChaplyginBlowup.TimePrimitiveGraph
import ChaplyginBlowup.TimeZeroEndpoint
import ChaplyginBlowup.TimeHilbertContinuous
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A classical time-dependent spatial test gives its usual H¹ time graph. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.TimeSobolev

set_option maxHeartbeats 3900000 in
theorem exists_timeTestGraph {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u du : ℝ → E}
    (hu : ContinuousOn u (Icc 0 T)) (hd : ContinuousOn du (Icc 0 T))
    (hdu : ∀ t ∈ Icc 0 T, HasDerivAt u (du t) t) :
    ∃ w : H1 (E := E) T, (w : Graph T E).fst = continuousTimeL2 hu ∧
      (w : Graph T E).snd = continuousTimeL2 hd ∧ ∀ t : Icc (0 : ℝ) T, trace hT w t = u t := by
  let D := continuousTimeL2 hd
  let c : smoothPaths E := ⟨fun _ => u 0,by
    change ContDiff ℝ ∞ (fun _ : ℝ => u 0)
    exact contDiff_const⟩
  let P := primitiveGraph hT.le D
  let W := smoothGraph T c + P
  have hW : W ∈ H1 (E := E) T :=
    (H1 T).add_mem (smoothInH1 T c).property (primitiveGraph_mem_H1 hT D)
  let w : H1 (E := E) T := ⟨W,hW⟩
  have hInt (t : Icc (0 : ℝ) T) : primitiveTrace hT.le D t = u t-u 0 := by
    have hν : (volume : Measure ℝ).restrict (Ioc 0 (t : ℝ)) ≤ timeMeasure T :=
      Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.property.2) le_rfl
    rw [primitiveTrace_apply,intervalIntegral.integral_of_le t.property.1,
      integral_congr_ae (ae_mono hν (continuousTimeL2_ae hd)),
      ← intervalIntegral.integral_of_le t.property.1]
    have hn : uIcc (0:ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le t.property.1]
      exact Icc_subset_Icc_right t.property.2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hdu s (hn hs))
      ((hd.mono hn).intervalIntegrable)
  have hfst : W.fst = continuousTimeL2 hu := by
    apply Lp.ext
    change (smoothGraph T c).fst+traceToLp hT.le (primitiveTrace hT.le D) =ᵐ[timeMeasure T]
      continuousTimeL2 hu
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      Lp.coeFn_add (smoothGraph T c).fst (traceToLp hT.le (primitiveTrace hT.le D)),
      smoothGraph_fst_ae T c,traceToLp_ae hT.le (primitiveTrace hT.le D),
      continuousTimeL2_ae hu] with t ht h₀ h₁ h₂ h₃
    let t' : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self ht⟩
    change (smoothGraph T c).fst t = u 0 at h₁
    rw [h₀,Pi.add_apply,h₁,h₂,h₃,traceExtension,projIcc_of_mem _ t'.property,hInt]
    abel
  have hsnd : (smoothGraph T c).snd = 0 := by
    apply Lp.ext
    filter_upwards [smoothGraph_snd_ae T c,
      Lp.coeFn_zero E 2 (timeMeasure T)] with t h₀ h₁
    change (smoothGraph T c).snd t = deriv (fun _ : ℝ => u 0) t at h₀
    simp only [h₀,h₁,Pi.zero_apply,deriv_const]
  refine ⟨w,hfst,?_,?_⟩
  · change (smoothGraph T c).snd+D = D
    rw [hsnd,zero_add]
  · intro t
    have hAE : traceExtension hT.le (trace hT w) =ᵐ[timeMeasure T] u := by
      have hh := trace_ae_eq hT w
      change (W.fst : ℝ → E) =ᵐ[timeMeasure T] traceExtension hT.le (trace hT w) at hh
      rw [hfst] at hh
      exact hh.symm.trans (continuousTimeL2_ae hu)
    have hIcc : traceExtension hT.le (trace hT w) =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)] u := by
      rwa [← restrict_Ioc_eq_restrict_Icc]
    have hh := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne hIcc
      ((trace hT w).continuous.comp continuous_projIcc).continuousOn hu t.property
    simpa only [traceExtension,projIcc_of_mem _ t.property,Subtype.eta] using hh

end ChaplyginBlowup.TimeSobolev
