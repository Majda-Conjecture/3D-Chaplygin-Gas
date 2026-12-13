import ChaplyginBlowup.AcousticCutoffClosedTrace
import ChaplyginBlowup.AcousticWeakLocalization

/-! The actual closed pressure and homogeneous-potential traces remain
those of the cutoff weak equations, with their original initial values. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- Read the actual cutoff trace as an L²-valued representative on the
original time window. -/
theorem cutoffTrace_ae {T : ℝ} (hT : 0 ≤ T) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (U : Trace T (Lp ℝ q (volume : Measure Space))) (V : Trace T ScalarL2)
    {χ : Space → ℝ} {w : SpaceTime → ℝ}
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => w (t,x)) =ᵐ[volume] (traceExtension hT U t : Lp ℝ q (volume : Measure Space)))
    (hV : ∀ t : Icc (0:ℝ) T, (V t : Space → ℝ) =ᵐ[volume] fun x => χ x*U t x) :
    ∀ᵐ t ∂timeMeasure T, (fun x => cutField χ w (t,x)) =ᵐ[volume] traceToLp hT V t := by
  filter_upwards [hU,traceToLp_ae hT V] with t ht hTt
  let s := projIcc 0 T hT t
  have hRep := hV s
  change traceToLp hT V t = V s at hTt
  rw [hTt]
  filter_upwards [ht,hRep] with x hx hxr
  change χ x*w (t,x) = V s x
  rw [hxr,hx]
  rfl

/-- A vanishing original value has a vanishing cutoff trace at the
same observation time. -/
theorem cutoffTrace_zero {T : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (U : Trace T (Lp ℝ q (volume : Measure Space))) (V : Trace T ScalarL2)
    {χ : Space → ℝ} (hV : ∀ t : Icc (0:ℝ) T, (V t : Space → ℝ) =ᵐ[volume] fun x => χ x*U t x)
    (t : Icc (0:ℝ) T) (h : U t = 0) : V t = 0 := by
  apply Lp.ext
  filter_upwards [hV t,Lp.coeFn_zero ℝ q volume,Lp.coeFn_zero ℝ 2 volume] with x hx hq h₂
  rw [hx,h]
  change χ x*(0 : Lp ℝ q (volume : Measure Space)) x = (0 : ScalarL2) x
  rw [hq,h₂]
  simp only [Pi.zero_apply,mul_zero]

/-- The two cutoff traces are the actual weak equation representatives
and share a spatial support and the initial values inherited from the
same physical pressure and homogeneous potential. -/
theorem exists_cutoff_weakEquation_traces {T : ℝ} (hT : 0 ≤ T)
    {p ψ : SpaceTime → ℝ} (P : Trace T ScalarL2) (Ψ : Trace T Potential)
    (hP : ∀ᵐ t ∂timeMeasure T, (fun x => p (t,x)) =ᵐ[volume] (traceExtension hT P t : ScalarL2))
    (hΨ : ∀ᵐ t ∂timeMeasure T, (fun x => ψ (t,x)) =ᵐ[volume] (traceExtension hT Ψ t : Potential))
    {χ : Space → ℝ} (hχ : Continuous χ) (hK : HasCompactSupport χ) :
    ∃ W Z : Trace T ScalarL2,
      (∀ᵐ t ∂timeMeasure T, (fun x => cutField χ p (t,x)) =ᵐ[volume] traceToLp hT W t) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => cutField χ ψ (t,x)) =ᵐ[volume] traceToLp hT Z t) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ tsupport χ → W t x = 0 ∧ Z t x = 0) ∧
      (P (leftEndpoint hT) = 0 → W (leftEndpoint hT) = 0) ∧
      (Ψ (leftEndpoint hT) = 0 → Z (leftEndpoint hT) = 0) := by
  obtain ⟨W,Z,hW,hZ,hSupport⟩ := exists_closed_acousticCutoffTraces P Ψ hχ hK
  exact ⟨W,Z,cutoffTrace_ae hT P W hP hW,cutoffTrace_ae hT Ψ Z hΨ hZ,hSupport,
    cutoffTrace_zero P W hW _,cutoffTrace_zero Ψ Z hZ _⟩

end ChaplyginBlowup.Acoustic
