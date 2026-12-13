import ChaplyginBlowup.AcousticContinuousPotential
import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.AcousticClosedSlabFluxCoefficient
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A continuous actual kinetic trace of a weak field determines all
the canonical trace representatives needed for spatial smoothing. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 5000000 in
/-- Recover the pressure, gradient and normalized potential traces of
the same weak solution. The endpoint gradient constraint follows
from its interior almost-everywhere constraint and continuity. -/
theorem exists_original_traces_of_sobolev_kineticTrace {T : ℝ} (hT : 0 < T)
    (U : Variables ℝ) (E : Trace T EnergySpace) (hU : U.Sobolev (timeMeasure T))
    (hE : ∀ t : Icc (0:ℝ) T, (fun x => U.kineticPair (t,x)) =ᵐ[volume] E t) :
    ∃ (P : Trace T ScalarL2) (Ψ : Trace T Potential) (Q : Trace T SpatialL2),
      (∀ t, (Ψ t,Q t) ∈ homogeneousSpace (volume : Measure Space)) ∧
      (∀ t : Icc (0:ℝ) T, (fun x => U.p (t,x)) =ᵐ[volume] P t ∧
        (fun x => U.q (t,x)) =ᵐ[volume] Q t) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => U.p (t,x)) =ᵐ[volume] (traceExtension hT.le P t : ScalarL2)) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => U.potential (t,x)) =ᵐ[volume] (traceExtension hT.le Ψ t : Potential)) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => U.q (t,x)) =ᵐ[volume] (traceExtension hT.le Q t : SpatialL2)) := by
  let P := acousticScalarL2.compLeftContinuous ℝ (Icc 0 T) E
  let Q := acousticVectorL2.compLeftContinuous ℝ (Icc 0 T) E
  have hp (t : Icc (0:ℝ) T) : (fun x => U.p (t,x)) =ᵐ[volume] P t := by
    filter_upwards [hE t,acousticScalarL2_ae (E t)] with x hx hP
    change U.p (t,x) = acousticScalarL2 (E t) x
    exact (congrArg (fun u : WithLp 2 (ℝ × Space) => u.fst) hx).trans hP.symm
  have hq (t : Icc (0:ℝ) T) : (fun x => U.q (t,x)) =ᵐ[volume] Q t := by
    filter_upwards [hE t,acousticVectorL2_ae (E t)] with x hx hQ
    change U.q (t,x) = acousticVectorL2 (E t) x
    exact (congrArg (fun u : WithLp 2 (ℝ × Space) => u.snd) hx).trans hQ.symm
  have hw : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hG : ∀ᵐ t ∂timeMeasure T, ∃ g : gradientSpace (volume : Measure Space),
      g.val = traceExtension hT.le Q t ∧
        (fun x => U.potential (t,x)) =ᵐ[volume] potentialOf g := by
    filter_upwards [hw,hU.slices] with t ht h
    obtain ⟨g,hg,hψ⟩ := h
    refine ⟨g,?_ ,hψ⟩
    apply Lp.ext
    change (g.val : Space → Space) =ᵐ[volume] Q (projIcc 0 T hT.le t)
    rw [projIcc_of_mem hT.le ht]
    exact hg.symm.trans (hq ⟨t,ht⟩)
  let L : EnergySpace →L[ℝ] SpatialL2 := PiolaSolenoidal.starProjection.comp acousticVectorL2
  have hGrad : (fun t => L (traceExtension hT.le E t)) =ᵐ[timeMeasure T] fun _ => 0 := by
    filter_upwards [hG] with t ht
    obtain ⟨g,hg,_⟩ := ht
    change traceExtension hT.le E t ∈ AcousticGradientConstraint
    apply (mem_acousticGradientConstraint_iff _).mpr
    change traceExtension hT.le Q t ∈ gradientSpace (volume : Measure Space)
    rw [← hg]
    exact g.property
  have hGrad' : (fun t => L (traceExtension hT.le E t)) =ᵐ[volume.restrict (Icc 0 T)] fun _ => 0 := by
    simpa only [timeMeasure,restrict_Ioc_eq_restrict_Icc] using hGrad
  have hc : Continuous (fun t => L (traceExtension hT.le E t)) :=
    L.continuous.comp (E.continuous.comp continuous_projIcc)
  have hAll := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne hGrad' hc.continuousOn continuousOn_const
  have hEgrad (t : Icc (0:ℝ) T) : E t ∈ AcousticGradientConstraint := by
    change L (E t) = 0
    simpa only [traceExtension,projIcc_of_mem _ t.property,Subtype.eta] using hAll t.property
  obtain ⟨Ψ,hΨ⟩ := exists_continuousPotential_of_energyTrace E hEgrad
  refine ⟨P,Ψ,Q,hΨ,fun t => ⟨hp t,hq t⟩,?_,?_,?_⟩
  · filter_upwards [hw] with t ht
    simpa only [traceExtension,projIcc_of_mem _ ht] using hp ⟨t,ht⟩
  · filter_upwards [hG] with t ht
    obtain ⟨g,hg,hψ⟩ := ht
    have hp' : (traceExtension hT.le Ψ t,g.val) ∈ homogeneousSpace (volume : Measure Space) := by
      rw [hg]
      exact hΨ (projIcc 0 T hT.le t)
    have he := (unique_potential volume 1 (by simp) g.property).unique (potentialOf_mem g) hp'
    simpa only [he] using hψ
  · filter_upwards [hw] with t ht
    simpa only [traceExtension,projIcc_of_mem _ ht] using hq ⟨t,ht⟩

end ChaplyginBlowup.Acoustic
