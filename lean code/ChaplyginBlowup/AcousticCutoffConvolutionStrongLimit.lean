import ChaplyginBlowup.AcousticSpatialStateL2Convergence
import ChaplyginBlowup.AcousticMollifiedStateReadout
import ChaplyginBlowup.AcousticMollifiedPhysicalFields
import ChaplyginBlowup.AcousticSobolevSpatialCutoff
import ChaplyginBlowup.AcousticCutoffStateL2
import ChaplyginBlowup.SymmetricPhysicalTesting

/-! Strong space-time approximation of the actual fixed cutoff state
by the same convolved closed traces used in the acoustic estimate. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 4800000 in
/-- Both pressure and physical gradient of the actual weak cutoff are
joint L² fields. The original state and its Hardy term bound the error. -/
theorem Variables.Sobolev.spatialCut_components_memLp {τ : Measure ℝ} [SFinite τ]
    {U : Variables ℝ} (hU : U.Sobolev τ)
    (hp : MemLp U.p 2 (τ.prod volume)) (hq : MemLp U.q 2 (τ.prod volume))
    {R : ℝ} (hR : 0 < R) :
    MemLp (U.spatialCut R).p 2 (τ.prod volume) ∧ MemLp (U.spatialCut R).q 2 (τ.prod volume) := by
  let Y := U.spatialCut R
  have hY := hU.spatialCut_preserves hR
  obtain ⟨K,hK,hCut⟩ := Variables.cutError_bound
  have hDom := (hU.size_memLp hp hq).const_mul (K+1)
  have hBound (z : SpaceTime) : ‖Y.p z‖ ≤ (K+1)*U.size z ∧ ‖Y.q z‖ ≤ (K+1)*U.size z := by
    have h := hCut U R hR z
    rw [Real.norm_of_nonneg (show 0 ≤ U.cutError R z from add_nonneg (abs_nonneg _) (norm_nonneg _))] at h
    have hp₀ := abs_add_le (Y.p z-U.p z) (U.p z)
    have hq₀ := norm_add_le (Y.q z-U.q z) (U.q z)
    rw [_root_.sub_add_cancel (Y.p z) (U.p z)] at hp₀
    rw [_root_.sub_add_cancel (Y.q z) (U.q z)] at hq₀
    obtain ⟨hp₁,hq₁,_⟩ := U.components_le_size z
    change |Y.p z-U.p z|+‖Y.q z-U.q z‖ ≤ K*U.size z at h
    rw [Real.norm_eq_abs]
    exact ⟨by linarith only [hp₀,hp₁,h,norm_nonneg (Y.q z-U.q z)],
      by linarith only [hq₀,hq₁,h,abs_nonneg (Y.p z-U.p z)]⟩
  exact ⟨hDom.mono' hY.p_meas (Eventually.of_forall fun z => (hBound z).1),
    hDom.mono' hY.q_meas (Eventually.of_forall fun z => (hBound z).2)⟩

set_option maxHeartbeats 5000000 in
/-- All three physical fields of the actual smoothed traces converge in
joint L² to the original cutoff state. The pressure, gradient and Hardy
component here are exactly those in the original energy estimate. -/
theorem cutoff_spatialConvolution_state_l2_errors {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    {U : Variables ℝ} (hU : U.Sobolev (timeMeasure T))
    (hp : MemLp U.p 2 ((timeMeasure T).prod volume)) (hq : MemLp U.q 2 ((timeMeasure T).prod volume))
    (P Ψ : Trace T ScalarL2)
    (hP : ∀ᵐ t ∂timeMeasure T, (fun x => (U.spatialCut R).p (t,x)) =ᵐ[volume] traceToLp hT P t)
    (hΨ : ∀ᵐ t ∂timeMeasure T, (fun x => (U.spatialCut R).potential (t,x)) =ᵐ[volume] traceToLp hT Ψ t)
    (hSupport : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ tsupport (outerCutoff R) → P t x = 0 ∧ Ψ t x = 0) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let Y := U.spatialCut R
    let V (n : ℕ) := Variables.ofFields
      (fun z => spatialConvolution (spatialSmoothingTest n) (fun x => traceExtension hT P z.1 x) z.2)
      (fun z => spatialConvolution (spatialSmoothingTest n) (fun x => traceExtension hT Ψ z.1 x) z.2)
    (∀ n, (V n).Sobolev τ) ∧
    Tendsto (fun n => eLpNorm ((V n).p-Y.p) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm ((V n).q-Y.q) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm ((V n).radial-Y.radial) 2 μ) atTop (𝓝 0) := by
  intro τ μ Y V
  let χ := outerCutoff R
  let K := tsupport χ
  have hK : IsCompact K := (outerCutoff_compact hR).isCompact
  have hY := hU.spatialCut_preserves hR
  have hY₀ : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ K → Y.potential (t,x) = 0 :=
    Eventually.of_forall fun t => Eventually.of_forall fun x hx => by
      change χ x*U.potential (t,x) = 0
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  obtain ⟨hPy,hQy⟩ := hU.spatialCut_components_memLp hp hq hR
  obtain ⟨hJ,hJP,hJQ,hJR⟩ := hY.spatiallyMollify_acoustic_l2_errors_zero hK hY₀ hPy hQy
  let J (n : ℕ) : Variables ℝ :=
    ⟨spatiallyMollify n Y.p,spatiallyMollify n Y.q,spatiallyMollify n Y.potential⟩
  have hV (n : ℕ) : (V n).Sobolev τ := (spatialConvolution_acoustic_state_readout hT P Ψ
    (spatialSmoothingTest n) hK
    (fun t => (hSupport t).mono fun x hx hx' => (hx hx').1)
    (fun t => (hSupport t).mono fun x hx hx' => (hx hx').2)).2.1
  have hEq (n : ℕ) :
      ((V n).p =ᵐ[μ] (J n).p) ∧ ((V n).q =ᵐ[μ] (J n).q) ∧ ((V n).potential =ᵐ[μ] (J n).potential) := by
    have hRep := hU.spatialConvolution_cutoffTrace_eq hT P Ψ (spatialSmoothingTest n)
      (outerCutoff_smooth R) hP hΨ
    refine ⟨ae_eq_of_timeSlices (hV n).p_meas (hJ n).p_meas ?_,
      ae_eq_of_timeSlices (hV n).q_meas (hJ n).q_meas ?_,
      ae_eq_of_timeSlices (hV n).potential_meas (hJ n).potential_meas ?_⟩
    · exact hRep.mono fun _ ht => Eventually.of_forall fun x => congrFun ht.1 x
    · exact hRep.mono fun _ ht => Eventually.of_forall fun x => congrFun ht.2.2 x
    · exact hRep.mono fun _ ht => Eventually.of_forall fun x => congrFun ht.2.1 x
  refine ⟨hV, hJP.congr fun n => eLpNorm_congr_ae ((hEq n).1.symm.sub (Filter.EventuallyEq.rfl)),
    hJQ.congr fun n => eLpNorm_congr_ae ((hEq n).2.1.symm.sub (Filter.EventuallyEq.rfl)),?_⟩
  apply hJR.congr
  intro n
  apply eLpNorm_congr_ae
  have hR' : (J n).radial =ᵐ[μ] (V n).radial :=
    (hEq n).2.2.symm.mono fun z hz => congrArg (· / ‖z.2‖) hz
  exact hR'.sub (Filter.EventuallyEq.rfl)

end ChaplyginBlowup.Acoustic
