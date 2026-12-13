import ChaplyginBlowup.OpenAIGeometry.SmoothTimePaths
import ChaplyginBlowup.SpatialWeakDerivative
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The bounded continuous representative commutes with the first time
derivative of the same closed Sobolev path. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology BoundedContinuousFunction

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private abbrev RepPair (E : Type*) [NormedAddCommGroup E] :=
  HilbertSpatialL2 E × (Space →ᵇ E)

private def boundedRepresentativePairs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (RepPair E) where
  carrier := {u | (u.1 : Space → E) =ᵐ[volume] (u.2 : Space → E)}
  zero_mem' := Lp.coeFn_zero E 2 (volume : Measure Space)
  add_mem' := by
    intro u v hu hv
    change (u.1 : Space → E) =ᵐ[volume] (u.2 : Space → E) at hu
    change (v.1 : Space → E) =ᵐ[volume] (v.2 : Space → E) at hv
    change ((u.1+v.1 : HilbertSpatialL2 E) : Space → E) =ᵐ[volume]
      ((u.2+v.2 : Space →ᵇ E) : Space → E)
    filter_upwards [hu,hv,Lp.coeFn_add u.1 v.1] with x hu hv hx
    change (u.1+v.1) x = u.1 x+v.1 x at hx
    change (u.1+v.1) x = u.2 x+v.2 x
    exact hx.trans (congrArg₂ (· + ·) hu hv)
  smul_mem' := by
    intro r u hu
    change (u.1 : Space → E) =ᵐ[volume] (u.2 : Space → E) at hu
    change ((r • u.1 : HilbertSpatialL2 E) : Space → E) =ᵐ[volume]
      ((r • u.2 : Space →ᵇ E) : Space → E)
    filter_upwards [hu,Lp.coeFn_smul r u.1] with x hu hx
    rw [hx,BoundedContinuousFunction.smul_apply]
    exact congrArg (r • ·) hu

private theorem isClosed_boundedRepresentativePairs (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsClosed (boundedRepresentativePairs E : Set (RepPair E)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u y hu hy
  let _ : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  have hL := (continuous_fst.tendsto y).comp hy
  obtain ⟨s,hs,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hRep : ∀ n : ℕ, ((u n).1 : Space → E) =ᵐ[volume] ((u n).2 : Space → E) := hu
  change (y.1 : Space → E) =ᵐ[volume] (y.2 : Space → E)
  filter_upwards [hAE,ae_all_iff.mpr hRep] with x hx hEq
  have hR := ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto y.2).comp
    ((continuous_snd.tendsto y).comp (hy.comp hs.tendsto_atTop))
  exact tendsto_nhds_unique hx (hR.congr (fun n => (hEq (s n)).symm))

set_option maxHeartbeats 7000000 in
theorem hasDerivWithinAt_boundedSpatialRepresentative_of_closedTrace {T : ℝ} (hT : 0 < T)
    (U D : Trace T (HilbertSpatialL2 E)) (C R : Trace T (Space →ᵇ E))
    (hU : ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT.le U) (D t) (Icc 0 T) (t:ℝ))
    (hC : ∀ t, (U t : Space → E) =ᵐ[volume] (C t : Space → E))
    (hR : ∀ t, (D t : Space → E) =ᵐ[volume] (R t : Space → E))
    (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (traceExtension hT.le C) (R t) (Icc 0 T) (t:ℝ) := by
  let V := boundedRepresentativePairs E
  let _ : CompleteSpace V := (isClosed_boundedRepresentativePairs E).isComplete.completeSpace_coe
  let p (s : ℝ) := projIcc 0 T hT.le s
  let A (s : ℝ) : V := ⟨(D (p s),R (p s)), hR (p s)⟩
  have hA : Continuous A :=
    ((D.continuous.comp continuous_projIcc).prodMk (R.continuous.comp continuous_projIcc)).subtype_mk _
  let L : V →L[ℝ] HilbertSpatialL2 E := (ContinuousLinearMap.fst ℝ _ _).comp V.subtypeL
  let K : V →L[ℝ] (Space →ᵇ E) := (ContinuousLinearMap.snd ℝ _ _).comp V.subtypeL
  let u := traceExtension hT.le C
  let g := traceExtension hT.le R
  have hg : Continuous g := R.continuous.comp continuous_projIcc
  have hEq (s : ℝ) (hs : s ∈ Icc 0 T) : u s = C (leftEndpoint hT.le)+(∫ r in 0..s, g r) := by
    let J : V := ∫ r in 0..s, A r
    have hI : IntervalIntegrable A volume 0 s := hA.intervalIntegrable 0 s
    have hL : (∫ r in 0..s, traceExtension hT.le D r) = L J := L.intervalIntegral_comp_comm hI
    have hK : (∫ r in 0..s, g r) = K J := K.intervalIntegral_comp_comm hI
    have hHilbert := EulerContinuousTimeIntegral.eq_initial_add_integral T hT.le D
      (traceExtension hT.le U) hU ⟨s,hs⟩
    rw [EulerContinuousTimeIntegral.integral_apply] at hHilbert
    change traceExtension hT.le U s = traceExtension hT.le U 0+
      (∫ r in 0..s, traceExtension hT.le D r) at hHilbert
    rw [hL] at hHilbert
    have hLeft : U ⟨s,hs⟩-U (leftEndpoint hT.le) = L J := by
      apply sub_eq_iff_eq_add.mpr
      simpa only [traceExtension,projIcc_of_mem hT.le hs,
        show projIcc 0 T hT.le 0 = leftEndpoint hT.le from projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le),
        add_comm] using hHilbert
    let B (r : Icc (0:ℝ) T) : V := ⟨(U r,C r), hC r⟩
    let Q := B ⟨s,hs⟩-B (leftEndpoint hT.le)
    have hQ : (L Q : Space → E) =ᵐ[volume] (K Q : Space → E) := Q.property
    have hJ : (L J : Space → E) =ᵐ[volume] (K J : Space → E) := J.property
    change L Q = L J at hLeft
    rw [hLeft] at hQ
    have hRepEq : (K Q : Space → E) = (K J : Space → E) :=
      (Continuous.ae_eq_iff_eq (volume : Measure Space) (K Q).continuous (K J).continuous).mp
        (hQ.symm.trans hJ)
    have hRight : K Q = K J := BoundedContinuousFunction.ext (congrFun hRepEq)
    change C ⟨s,hs⟩-C (leftEndpoint hT.le) = K J at hRight
    rw [show u s = C ⟨s,hs⟩ by simp only [u,traceExtension,projIcc_of_mem hT.le hs],hK]
    exact (sub_eq_iff_eq_add.mp hRight).trans (add_comm _ _)
  have hRate : g t = R t := by
    simp only [g,traceExtension,projIcc_of_mem hT.le t.property]
  have h := ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter volume _) hg.continuousAt).const_add
    (C (leftEndpoint hT.le))).hasDerivWithinAt (s := Icc 0 T)
  rw [hRate] at h
  exact h.congr_of_mem (fun s hs => hEq s hs) t.property

end ChaplyginBlowup.TimeSobolev
