import ChaplyginBlowup.LinearEvolutionAngularInvariance
import ChaplyginBlowup.LinearEvolutionOfContinuousGenerator
import ChaplyginBlowup.TransverseHistoryBoundAtActivation

/-! At a fixed particle label the transverse frame does not depend on the
angle. The actual trace with zero historical displacement or zero initial
value therefore has the same angular period and zero angular mean as its force. -/

noncomputable section

open Set Function ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open Angle TimeSobolev Variational EulerLinearDuhamel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 12000000 in
theorem transverseTrace_angleInvariance_of_frameTraces {T C Kf L period : ℝ}
    (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2)
    (Q Q₁ : Trace T (E →L[ℝ] F)) (V H : Trace T (F →L[ℝ] F))
    (B : Trace T (E →L[ℝ] E)) (P : Trace T (F →L[ℝ] E))
    (f : ℝ → Trace T F) (W : ℝ → Trace T E)
    (hFrame : ∀ t : Icc (0:ℝ) T, t ≤ s → Q₁ t = (V t).comp (Q t))
    (hD : ∀ t : Icc (0:ℝ) T, t ≤ s →
      HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) Q) (Q₁ t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension (s.property.1.trans s.property.2) Q₁)
      (-((traceExtension (s.property.1.trans s.property.2) H t).comp
        (traceExtension (s.property.1.trans s.property.2) Q t))) t)
    (hV : ∀ t : Icc (0:ℝ) T, t ≤ s → ‖V t‖ ≤ L)
    (hH : ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ⟪H t z,z⟫ ≤ C*‖z‖^2)
    (hFiber : ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ‖z‖ ≤ Kf*‖Q t z‖)
    (hB : ∀ t : Icc (0:ℝ) T, t ≤ s →
      B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint).comp (Q₁ t))
    (hf : Continuous f) (hW : Continuous W) (hfPeriod : Periodic f period)
    (hfMean : ∀ t : Icc (0:ℝ) T, averageOf period (fun θ => f θ t) = 0)
    (hMean : 0 < (s:ℝ) → ∀ θ, totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 (W θ))) = 0)
    (hInit : (s:ℝ) = 0 → ∀ θ, W θ s = 0)
    (hRate : ∀ θ (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (W θ))
        (B t (W θ t)+P t (f θ t)) (Icc 0 T) (t:ℝ)) :
    Periodic W period ∧ averageOf period W = 0 ∧
      ∀ t : Icc (0:ℝ) T, Periodic (fun θ => Q t (W θ t)) period ∧
        averageOf period (fun θ => Q t (W θ t)) = 0 := by
  let hT := s.property.1.trans s.property.2
  let projF : Trace T F →L[ℝ] Trace T E := traceClmApply T P
  let g := projF ∘ f
  have hg : Continuous g := projF.continuous.comp hf
  have hgPeriod : Periodic g period := fun θ => congrArg projF (hfPeriod θ)
  have hAvgF : averageOf period f = 0 := by
    ext t
    let e : Trace T F →L[ℝ] F := ContinuousMap.evalCLM ℝ t
    change e (averageOf period f) = 0
    unfold averageOf at hfMean ⊢
    rw [map_smul,← e.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]
    exact hfMean t
  have hgMean : averageOf period g = 0 := by
    have h := congrArg projF hAvgF
    unfold averageOf at h ⊢
    simpa only [map_smul,projF.intervalIntegral_comp_comm (hf.intervalIntegrable _ _),map_zero,g,
      Function.comp_def] using h
  obtain ⟨U,_⟩ := Evolution.exists_of_continuousGenerator hT B
  let κ := (1-C*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*L)^2)
  let K := 2*Real.sqrt s*(1+‖B‖*(((s:ℝ)/Real.pi)*‖Q‖^2/κ))
  let D := 1+K*(Real.sqrt s*‖B‖)
  have hHistory (hs : 0 < (s:ℝ)) := (transverseHistory_prescribedMean_bound_at_activation s hs hC hKf hL hGap
    (norm_nonneg Q) (norm_nonneg B) Q Q₁ V H B hFrame hD hD₁ hV hH hFiber le_rfl le_rfl hB).2.2
  have hR (θ : ℝ) (t : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension hT (W θ))
      (B t (W θ t)+g θ t) (Icc 0 T) (t:ℝ) := hRate θ t
  have hM (hs : 0 < (s:ℝ)) (θ : ℝ) : totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 (W θ))) = (s:ℝ) • (0:E) := by
    simpa only [smul_zero] using hMean hs θ
  have hP := U.forcedTrace_periodic_of_prescribedData s (C := D) (K := K) g W (fun _ => 0) hHistory
    hgPeriod (fun _ => rfl) hM hInit hR
  have hZero : averageOf period (fun _ : ℝ => (0:E)) = 0 := by simp [averageOf]
  have hAvg := U.forcedTrace_average_eq_zero_of_zero_mean_data s (C := D) (K := K) period g W
    (fun _ => 0) hHistory hg hW hgMean hZero hM hInit hR
  refine ⟨hP,hAvg,fun t => ⟨fun θ => congrArg (fun w : Trace T E => Q t (w t)) (hP θ),?_⟩⟩
  let Lq : Trace T E →L[ℝ] F := (Q t).comp (ContinuousMap.evalCLM ℝ t)
  have h := congrArg Lq hAvg
  unfold averageOf at h ⊢
  rw [map_smul, ← Lq.intervalIntegral_comp_comm (hW.intervalIntegrable _ _),map_zero] at h
  exact h

end ChaplyginBlowup.Ray
