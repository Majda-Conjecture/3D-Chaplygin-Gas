import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The closed derivative graph on the time slab in the definitions of
the manuscript's solution and forcing spaces. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrate a continuous slab trace up to an actual time of the slab. -/
private def traceIntervalIntegral {T : ℝ} (hT : 0 ≤ T) (t : Icc (0:ℝ) T) :
    Trace T E →L[ℝ] E := by
  let L : Trace T E →ₗ[ℝ] E := {
    toFun := fun f => ∫ s in 0..(t:ℝ), traceExtension hT f s
    map_add' := by
      intro f g
      exact intervalIntegral.integral_add
        ((f.continuous.comp continuous_projIcc).intervalIntegrable 0 (t:ℝ))
        ((g.continuous.comp continuous_projIcc).intervalIntegrable 0 (t:ℝ))
    map_smul' := by
      intro c f
      exact intervalIntegral.integral_smul c (traceExtension hT f) }
  refine L.mkContinuous (t:ℝ) fun f => ?_
  change ‖∫ s in 0..(t:ℝ), traceExtension hT f s‖ ≤ _
  simpa only [sub_zero,abs_of_nonneg t.property.1,mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := traceExtension hT f) (a := 0) (b := (t:ℝ)) (C := ‖f‖)
      (fun s _ => f.norm_coe_le_norm (projIcc 0 T hT s)))

private theorem traceIntervalIntegral_hasDerivAt {T : ℝ} (hT : 0 ≤ T)
    (f : Trace T E) (t : Icc (0:ℝ) T) :
    HasDerivAt (fun b => ∫ s in 0..b, traceExtension hT f s) (f t) t := by
  have hc : Continuous (traceExtension hT f) := f.continuous.comp continuous_projIcc
  simpa only [traceExtension,projIcc_of_mem hT t.property,Subtype.eta] using
    (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 (t:ℝ))
      (hc.stronglyMeasurableAtFilter volume (𝓝 (t:ℝ))) hc.continuousAt)

variable {q : ℕ} {H : Fin (q+1) → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]

private def slabTimeJetRelation {T : ℝ} (hT : 0 ≤ T) (freq : ℝ)
    (lower : ∀ i : Fin q, H i.castSucc →L[ℝ] H i.succ) (i : Fin q) (t : Icc (0:ℝ) T) :
    (∀ j, Trace T (H j)) →L[ℝ] H i.succ :=
  let evaluate : Trace T (H i.castSucc) →L[ℝ] H i.castSucc :=
    ContinuousMap.evalCLM ℝ t-ContinuousMap.evalCLM ℝ (leftEndpoint hT)
  (lower i).comp (evaluate.comp (ContinuousLinearMap.proj i.castSucc)) -
    freq • (traceIntervalIntegral hT t).comp (ContinuousLinearMap.proj i.succ)

/-- Coordinates are the time derivatives already multiplied by the factors
`freq⁻ʰ`. The ambient finite product uses the supremum norm. -/
def scaledSlabTimeJetGraph {T : ℝ} (hT : 0 ≤ T) (freq : ℝ)
    (lower : ∀ i : Fin q, H i.castSucc →L[ℝ] H i.succ) : Submodule ℝ (∀ i, Trace T (H i)) :=
  ⨅ i : Fin q, ⨅ t : Icc (0:ℝ) T, (slabTimeJetRelation hT freq lower i t).toLinearMap.ker

omit [∀ i, CompleteSpace (H i)] in
theorem isClosed_scaledSlabTimeJetGraph {T : ℝ} (hT : 0 ≤ T) (freq : ℝ)
    (lower : ∀ i : Fin q, H i.castSucc →L[ℝ] H i.succ) :
    IsClosed (scaledSlabTimeJetGraph hT freq lower : Set (∀ i, Trace T (H i))) := by
  have hEq : (scaledSlabTimeJetGraph hT freq lower : Set (∀ i, Trace T (H i))) =
      ⋂ i : Fin q, ⋂ t : Icc (0:ℝ) T, ((slabTimeJetRelation hT freq lower i t).toLinearMap.ker : Set _) := by
    simp only [scaledSlabTimeJetGraph,Submodule.coe_iInf]
  rw [hEq]
  exact isClosed_iInter fun i => isClosed_iInter fun t =>
    (slabTimeJetRelation hT freq lower i t).isClosed_ker

instance scaledSlabTimeJetGraph_completeSpace {T : ℝ} (hT : 0 ≤ T) (freq : ℝ)
    (lower : ∀ i : Fin q, H i.castSucc →L[ℝ] H i.succ) :
    CompleteSpace (scaledSlabTimeJetGraph hT freq lower) :=
  (isClosed_scaledSlabTimeJetGraph hT freq lower).completeSpace_coe

set_option maxHeartbeats 6000000 in
/-- Each adjacent normalized trace has the actual strong time derivative,
with the prescribed frequency factor, at every time of the closed slab. -/
theorem hasDerivWithinAt_of_scaledSlabTimeJetGraph {T : ℝ} (hT : 0 ≤ T) (freq : ℝ)
    (lower : ∀ i : Fin q, H i.castSucc →L[ℝ] H i.succ)
    (U : scaledSlabTimeJetGraph hT freq lower)
    (i : Fin q) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => lower i (traceExtension hT (U.1 i.castSucc) s))
      (freq • U.1 i.succ t) (Icc 0 T) t := by
  let f := U.1 i.castSucc
  let g := U.1 i.succ
  let F (b : ℝ) := lower i (f (leftEndpoint hT)) + freq • ∫ s in 0..b, traceExtension hT g s
  have hF (b : Icc (0:ℝ) T) : lower i (f b) = F b := by
    have hb : U.1 ∈ (slabTimeJetRelation hT freq lower i b).toLinearMap.ker :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp U.2 i) b
    have hEq := LinearMap.mem_ker.mp hb
    change lower i (f b-f (leftEndpoint hT)) - freq • traceIntervalIntegral hT b g = 0 at hEq
    rw [map_sub,sub_eq_zero] at hEq
    change lower i (f b)-lower i (f (leftEndpoint hT)) =
      freq • (∫ s in 0..(b:ℝ), traceExtension hT g s) at hEq
    exact sub_eq_iff_eq_add'.mp hEq
  have ht : HasDerivAt F (freq • g t) t :=
    ((traceIntervalIntegral_hasDerivAt hT g t).const_smul freq).const_add _
  refine ht.hasDerivWithinAt.congr (fun s hs => ?_) ?_
  · change lower i (f (projIcc 0 T hT s)) = F s
    rw [projIcc_of_mem hT hs]
    exact hF ⟨s,hs⟩
  · change lower i (f (projIcc 0 T hT t)) = F t
    rw [projIcc_of_mem hT t.property]
    exact hF t

set_option maxHeartbeats 6000000 in
/-- Continuous normalized time traces are in the closed graph once they
are related by the actual strong derivative on the slab. -/
theorem mem_scaledSlabTimeJetGraph_of_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T) (freq : ℝ)
    (lower : ∀ i : Fin q, H i.castSucc →L[ℝ] H i.succ) (U : ∀ i, Trace T (H i))
    (hDeriv : ∀ (i : Fin q) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (fun s => lower i (traceExtension hT (U i.castSucc) s))
        (freq • U i.succ t) (Icc 0 T) t) :
    U ∈ scaledSlabTimeJetGraph hT freq lower := by
  apply (Submodule.mem_iInf _).mpr
  intro i
  apply (Submodule.mem_iInf _).mpr
  intro t
  let f (s : ℝ) := lower i (traceExtension hT (U i.castSucc) s)
  let g (s : ℝ) := freq • traceExtension hT (U i.succ) s
  have hf : Continuous f := (lower i).continuous.comp
    ((U i.castSucc).continuous.comp continuous_projIcc)
  have hg : Continuous g := ((U i.succ).continuous.comp continuous_projIcc).const_smul freq
  have hI : (∫ s in 0..(t:ℝ), g s) = f t-f 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.property.1 hf.continuousOn ?_
      (hg.intervalIntegrable _ _)
    intro s hs
    have hst := hs.2.trans_le t.property.2
    have hs' : s ∈ Icc (0:ℝ) T := ⟨hs.1.le,hst.le⟩
    have hsd := (hDeriv i ⟨s,hs'⟩).hasDerivAt (Icc_mem_nhds hs.1 hst)
    simpa only [f,g,traceExtension,projIcc_of_mem hT hs'] using
      hsd.hasDerivWithinAt (s := Ioi s)
  have hf₀ : f 0 = lower i (U i.castSucc (leftEndpoint hT)) := by
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
    simp only [f,traceExtension,projIcc_of_mem hT h0,leftEndpoint]
  have hft : f t = lower i (U i.castSucc t) := by
    simp only [f,traceExtension,projIcc_of_mem hT t.property,Subtype.eta]
  apply LinearMap.mem_ker.mpr
  change lower i (U i.castSucc t-U i.castSucc (leftEndpoint hT)) -
    freq • (∫ s in 0..(t:ℝ), traceExtension hT (U i.succ) s) = 0
  rw [map_sub,sub_eq_zero,← hft,← hf₀,← hI]
  exact intervalIntegral.integral_smul freq _

omit [∀ i, CompleteSpace (H i)] in
theorem norm_scaledSlabTimeJetGraph_le_iff {T : ℝ} (hT : 0 ≤ T) (freq : ℝ)
    (lower : ∀ i : Fin q, H i.castSucc →L[ℝ] H i.succ)
    (U : scaledSlabTimeJetGraph hT freq lower) {K : ℝ} (hK : 0 ≤ K) :
    ‖U‖ ≤ K ↔ ∀ i, ‖U.1 i‖ ≤ K :=
  pi_norm_le_iff_of_nonneg hK

end ChaplyginBlowup.TimeSobolev
