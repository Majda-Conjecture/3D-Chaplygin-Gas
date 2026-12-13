import ChaplyginBlowup.TimeTestDensity
import ChaplyginBlowup.TimeTestPrimitive
import ChaplyginBlowup.TimePrimitiveGraph
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The genuine closure-defined zero-endpoint graph equals the kernel of both time traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions Interval ENNReal Topology

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ}

private abbrev timeTestValue (ψ : 𝓓(timeInterior T, E)) : TimeL2 T E := (testGraph T ψ).fst

private def scalarVectorTest (χ : 𝓓(timeInterior T, ℝ)) (e : E) : 𝓓(timeInterior T, E) :=
  TestFunction.postcompCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight e) χ

omit [CompleteSpace E] in
private theorem scalarVectorTest_apply (χ : 𝓓(timeInterior T, ℝ)) (e : E) (t : ℝ) :
    scalarVectorTest χ e t = χ t • e := rfl

omit [CompleteSpace E] in
private theorem scalarVectorTest_rep (χ : 𝓓(timeInterior T, ℝ)) (e : E) :
    (timeTestValue (scalarVectorTest χ e) : ℝ → E) =ᵐ[timeMeasure T] fun t => χ t • e :=
  (smoothGraph_fst_ae T (testPath T (scalarVectorTest χ e))).mono
    fun t ht => ht.trans (scalarVectorTest_apply χ e t)

private def timeTestScalarMap (χ : 𝓓(timeInterior T, ℝ)) : E →L[ℝ] TimeL2 T E := by
  let L : E →ₗ[ℝ] TimeL2 T E :=
    { toFun := fun e => timeTestValue (scalarVectorTest χ e)
      map_add' := fun e f => by
        apply Lp.ext
        filter_upwards [scalarVectorTest_rep χ (e + f), scalarVectorTest_rep χ e, scalarVectorTest_rep χ f,
          Lp.coeFn_add (timeTestValue (scalarVectorTest χ e)) (timeTestValue (scalarVectorTest χ f))]
          with t ht he hf hSum
        change (timeTestValue (scalarVectorTest χ e) + timeTestValue (scalarVectorTest χ f)) t = _ at hSum
        rw [ht, hSum, Pi.add_apply, he, hf, smul_add]
      map_smul' := fun r e => by
        apply Lp.ext
        filter_upwards [scalarVectorTest_rep χ (r • e), scalarVectorTest_rep χ e,
          Lp.coeFn_smul r (timeTestValue (scalarVectorTest χ e))] with t ht he hs
        change (r • timeTestValue (scalarVectorTest χ e)) t = _ at hs
        rw [RingHom.id_apply, ht, hs, Pi.smul_apply, he, smul_comm] }
  apply L.mkContinuous ‖timeTestValue χ‖
  intro e
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [scalarVectorTest_rep χ e, smoothGraph_fst_ae T (testPath T χ)] with t he ht
  change timeTestValue χ t = χ t at ht
  change ‖timeTestValue (scalarVectorTest χ e) t‖ ≤ _
  rw [he, ht, norm_smul, mul_comm]

def totalTimeIntegral (hT : 0 ≤ T) : TimeL2 T E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ (rightEndpoint hT)).comp (primitiveTrace hT)

theorem totalTimeIntegral_apply (hT : 0 ≤ T) (u : TimeL2 T E) :
    totalTimeIntegral hT u = ∫ t in 0..T, u t :=
  primitiveTrace_apply hT u (rightEndpoint hT)

private theorem totalTimeIntegral_test (hT : 0 ≤ T) (ψ : 𝓓(timeInterior T, E)) :
    totalTimeIntegral hT (timeTestValue ψ) = ∫ t, ψ t := by
  rw [totalTimeIntegral_apply hT, intervalIntegral.integral_of_le hT]
  have hSupp : Function.support (ψ : ℝ → E) ⊆ Ioc 0 T := by
    apply subset_trans (subset_tsupport _)
    exact ψ.tsupport_subset.trans Ioo_subset_Ioc_self
  have hAe := integral_congr_ae (smoothGraph_fst_ae T (testPath T ψ))
  have he := intervalIntegral.integral_eq_integral_of_support_subset (μ := (volume : Measure ℝ)) hSupp
  rw [intervalIntegral.integral_of_le hT] at he
  exact hAe.trans he

theorem H1_eq_primitiveGraph_of_left_zero (hT : 0 < T) (w : H1 (E := E) T)
    (h₀ : trace hT w (leftEndpoint hT.le) = 0) :
    (w : Graph T E) = primitiveGraph hT.le (w : Graph T E).snd := by
  have hw : trace hT w = primitiveTrace hT.le (w : Graph T E).snd := by
    apply ContinuousMap.ext
    intro t
    have ht := trace_sub_eq_integral hT w (leftEndpoint hT.le) t t.2.1
    rw [h₀, sub_zero] at ht
    exact ht.trans (primitiveTrace_apply hT.le _ t).symm
  have hValue := trace_toLp hT w
  rw [hw] at hValue
  apply WithLp.ofLp_injective 2
  exact Prod.ext hValue.symm rfl

set_option maxHeartbeats 900000 in
theorem primitiveGraph_mem_H10_of_zero_integral (hT : 0 < T) (u : TimeL2 T E)
    (hu : totalTimeIntegral hT.le u = 0) : primitiveGraph hT.le u ∈ H10 (E := E) T := by
  obtain ⟨χ, hχ⟩ := exists_timeTest_integral_one hT
  let I := totalTimeIntegral (E := E) hT.le
  let L := timeTestScalarMap (E := E) χ
  let Z (f : TimeL2 T E) := f - L (I f)
  have hZ : Continuous Z := continuous_id.sub (L.continuous.comp I.continuous)
  let S := {d : TimeL2 T E | primitiveGraph hT.le (Z d) ∈ H10 (E := E) T}
  have hS : IsClosed S :=
    (testGraph (E := E) T).range.isClosed_topologicalClosure.preimage ((primitiveGraph_continuous hT.le).comp hZ)
  have hDense : DenseRange (fun ψ : 𝓓(timeInterior T, E) => timeTestValue ψ) := denseRange_timeTest_values hT
  have hSub : Set.range (fun ψ : 𝓓(timeInterior T, E) => timeTestValue ψ) ⊆ S := by
    rintro _ ⟨ψ, rfl⟩
    let e := I (timeTestValue ψ)
    let χe := scalarVectorTest χ e
    let q := ψ - χe
    have hInt : (∫ t, q t) = 0 := by
      have h₁ : Integrable (ψ : ℝ → E) volume :=
        ψ.contDiff.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
      have h₂ : Integrable (χe : ℝ → E) volume :=
        χe.contDiff.continuous.integrable_of_hasCompactSupport χe.hasCompactSupport
      change (∫ t, ψ t - χe t) = 0
      rw [integral_sub h₁ h₂]
      have he : (∫ t, χe t) = e := by
        change (∫ t, χ t • e) = e
        rw [integral_smul_const, hχ, one_smul]
      rw [he, show e = ∫ t, ψ t from totalTimeIntegral_test hT.le ψ, sub_self]
    obtain ⟨ζ, hζ⟩ := exists_test_deriv_of_integral_zero hT q hInt
    let P : H10 (E := E) T := testInH10 T ζ
    have hRep : ((Z (timeTestValue ψ)) : ℝ → E) =ᵐ[timeMeasure T] q := by
      change ((timeTestValue ψ - timeTestValue χe : TimeL2 T E) : ℝ → E) =ᵐ[timeMeasure T] q
      filter_upwards [Lp.coeFn_sub (timeTestValue ψ) (timeTestValue χe),
        smoothGraph_fst_ae T (testPath T ψ), smoothGraph_fst_ae T (testPath T χe)] with t ht hψ hχ'
      change (timeTestValue ψ - timeTestValue χe) t = timeTestValue ψ t - timeTestValue χe t at ht
      change timeTestValue ψ t = ψ t at hψ
      change timeTestValue χe t = χe t at hχ'
      rw [ht, hψ, hχ']
      rfl
    have hd : (P : Graph T E).snd = Z (timeTestValue ψ) := by
      apply Lp.ext
      filter_upwards [smoothGraph_snd_ae T (testPath T ζ), hRep] with t ht hq
      exact (ht.trans (hζ t)).trans hq.symm
    have hP := H1_eq_primitiveGraph_of_left_zero hT (H10InH1 T P) (H10_trace_endpoints hT P).1
    change (P : Graph T E) = primitiveGraph hT.le (P : Graph T E).snd at hP
    rw [hd] at hP
    change primitiveGraph hT.le (Z (timeTestValue ψ)) ∈ H10 (E := E) T
    exact hP ▸ P.property
  have hEnd : u ∈ S := closure_minimal hSub hS (hDense u)
  change primitiveGraph hT.le (u - L (I u)) ∈ H10 (E := E) T at hEnd
  simpa only [show I u = 0 from hu, map_zero, sub_zero] using hEnd

/-- A graph in (H¹) with both actual time traces zero belongs to the
closure of compact smooth tests on the open interval. -/
theorem H1_mem_H10_of_trace_zero (hT : 0 < T) (w : H1 (E := E) T)
    (h₀ : trace hT w (leftEndpoint hT.le) = 0)
    (h₁ : trace hT w (rightEndpoint hT.le) = 0) : (w : Graph T E) ∈ H10 (E := E) T := by
  have ht := trace_sub_eq_integral hT w (leftEndpoint hT.le) (rightEndpoint hT.le) hT.le
  rw [h₀, h₁, sub_self] at ht
  rw [H1_eq_primitiveGraph_of_left_zero hT w h₀]
  exact primitiveGraph_mem_H10_of_zero_integral hT _ ((totalTimeIntegral_apply hT.le _).trans ht.symm)

end ChaplyginBlowup.TimeSobolev
