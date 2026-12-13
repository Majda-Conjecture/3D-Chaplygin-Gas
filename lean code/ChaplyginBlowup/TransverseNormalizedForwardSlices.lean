import ChaplyginBlowup.LinearEvolutionWeightedUniformSlice
import ChaplyginBlowup.LinearEvolutionWeightedEssSupBound

/-! The same normalized trace source drives the relative forward estimate
on every actual interval between activation and the sample time. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.TimeSobolev

open EulerLinearDuhamel

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace V] {ν : Measure V} [SFinite ν] {T : ℝ} {hT : 0 ≤ T}

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem traceExtension_apply_subtype (u : Trace T E) (t : Icc (0:ℝ) T) :
    traceExtension hT u t = u t := by
  unfold traceExtension
  rw [projIcc_of_mem hT t.property]

omit [CompleteSpace E] in
theorem norm_traceExtension_normalized (q : Trace T ℝ) (hq : ∀ t, 0 < q t) (u : Trace T E) (r : ℝ) :
    ‖(traceExtension hT q r)⁻¹ • traceExtension hT u r‖ = ‖traceExtension hT u r‖/traceExtension hT q r := by
  have hr : 0 ≤ traceExtension hT q r := (hq (projIcc 0 T hT r)).le
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr), inv_mul_eq_div]

set_option maxHeartbeats 5500000 in
theorem normalizedTrace_forward_l2 [IsSeparable ν]
    (B : V → Trace T (E →L[ℝ] E)) (U : ∀ x, Evolution T hT (B x))
    (W f : V → Trace T E) (q : Trace T ℝ) (hq : ∀ t, 0 < q t)
    (hRate : ∀ (x : V) (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (W x))
      (B x t (W x t)+f x t) (Icc 0 T) (t:ℝ))
    (s t : Icc (0:ℝ) T) (hst : s ≤ t) {J M : ℝ} (hJ : 0 ≤ J)
    (hProp : ∀ x (r : Icc (0:ℝ) T), s ≤ r → r ≤ t → ‖(U x).propagator t r‖ ≤ J*q t/q r)
    (hInitial : MemLp (fun x => (q s)⁻¹ • W x s) 2 ν)
    (hFinal : AEStronglyMeasurable (fun x => (q t)⁻¹ • W x t) ν) :
    let G (z : ℝ × V) := (traceExtension hT q z.1)⁻¹ • traceExtension hT (f z.2) z.1
    MemLp G 2 ((volume.restrict (Icc (0:ℝ) T)).prod ν) →
    (∀ r : ℝ, lpNorm (fun x => G (r,x)) 2 ν ≤ M) →
    MemLp (fun x => (q t)⁻¹ • W x t) 2 ν ∧
      lpNorm (fun x => (q t)⁻¹ • W x t) 2 ν ≤
        J*(lpNorm (fun x => (q s)⁻¹ • W x s) 2 ν+((t:ℝ)-(s:ℝ))*M) := by
  intro G hG hSlices
  let μ : Measure ℝ := volume.restrict (Icc (s:ℝ) (t:ℝ))
  have hμ : μ ≤ volume.restrict (Icc (0:ℝ) T) :=
    Measure.restrict_mono (Icc_subset_Icc s.property.1 t.property.2) le_rfl
  have he : (fun z : ℝ × V => ‖G z‖) = fun z => ‖traceExtension hT (f z.2) z.1‖/traceExtension hT q z.1 :=
    funext fun z => norm_traceExtension_normalized q hq (f z.2) z.1
  have hGμ := hG.mono_measure (Measure.prod_mono hμ le_rfl)
  have hG₀ := hGμ.norm
  rw [he] at hG₀
  have hSlices₀ : ∀ᵐ r ∂μ, lpNorm (fun x => ‖traceExtension hT (f x) r‖/traceExtension hT q r) 2 ν ≤ M := by
    filter_upwards [hGμ.1.prodMk_left] with r hr
    have he₀ := funext (fun x : V => congrFun he (r,x))
    rw [← he₀, lpNorm_norm hr]
    exact hSlices r
  have hRate₀ (x : V) (r : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension hT (W x))
      (B x r (traceExtension hT (W x) r)+f x r) (Icc 0 T) (r:ℝ) := by
    rw [traceExtension_apply_subtype]
    exact hRate x r
  have hForward := Evolution.normSlice_le_duration_of_relative_propagator (ν := ν)
    B U f q hq (fun x => traceExtension hT (W x)) hRate₀ s t hst (M := M) hJ hProp
  simpa only [traceExtension_apply_subtype] using hForward
    (by simpa only [traceExtension_apply_subtype] using hInitial)
    (by simpa only [traceExtension_apply_subtype] using hFinal) hG₀ hSlices₀

set_option maxHeartbeats 4800000 in
theorem normalizedTrace_forward_essSup
    (B : V → Trace T (E →L[ℝ] E)) (U : ∀ x, Evolution T hT (B x))
    (W f : V → Trace T E) (q : Trace T ℝ) (hq : ∀ t, 0 < q t)
    (hRate : ∀ (x : V) (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (W x))
      (B x t (W x t)+f x t) (Icc 0 T) (t:ℝ))
    (s t : Icc (0:ℝ) T) (hst : s ≤ t) {J M : ℝ} (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hProp : ∀ x (r : Icc (0:ℝ) T), s ≤ r → r ≤ t → ‖(U x).propagator t r‖ ≤ J*q t/q r)
    (hInitial : MemLp (fun x => (q s)⁻¹ • W x s) ∞ ν)
    (hFinal : AEStronglyMeasurable (fun x => (q t)⁻¹ • W x t) ν)
    (hG : ∀ᵐ z : ℝ × V ∂((volume.restrict (Icc (0:ℝ) T)).prod ν),
      ‖(traceExtension hT q z.1)⁻¹ • traceExtension hT (f z.2) z.1‖ ≤ M) :
    MemLp (fun x => (q t)⁻¹ • W x t) ∞ ν ∧
      lpNorm (fun x => (q t)⁻¹ • W x t) ∞ ν ≤
        J*(lpNorm (fun x => (q s)⁻¹ • W x s) ∞ ν+((t:ℝ)-(s:ℝ))*M) := by
  let μ : Measure ℝ := volume.restrict (Icc (s:ℝ) (t:ℝ))
  have hμ : μ ≤ volume.restrict (Icc (0:ℝ) T) :=
    Measure.restrict_mono (Icc_subset_Icc s.property.1 t.property.2) le_rfl
  have hG₀ : ∀ᵐ z : ℝ × V ∂(μ.prod ν), ‖traceExtension hT (f z.2) z.1‖/traceExtension hT q z.1 ≤ M := by
    filter_upwards [hG.filter_mono (ae_mono (Measure.prod_mono hμ le_rfl))] with z hz
    rwa [norm_traceExtension_normalized q hq (f z.2) z.1] at hz
  have hRate₀ (x : V) (r : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension hT (W x))
      (B x r (traceExtension hT (W x) r)+f x r) (Icc 0 T) (r:ℝ) := by
    rw [traceExtension_apply_subtype]
    exact hRate x r
  have hForward := Evolution.essSupSlice_le_of_relative_propagator (ν := ν)
    B U f q hq (fun x => traceExtension hT (W x)) hRate₀ s t hst hJ hM hProp
  simpa only [traceExtension_apply_subtype] using hForward
    (by simpa only [traceExtension_apply_subtype] using hInitial)
    (by simpa only [traceExtension_apply_subtype] using hFinal) hG₀

end ChaplyginBlowup.TimeSobolev
