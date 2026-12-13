import ChaplyginBlowup.SymmetricWeakUnprojected
import ChaplyginBlowup.SymmetricSlabWeakEnergy
import ChaplyginBlowup.SymmetricSlabFeedbackIdentity

/-! A strong trajectory with the original generator has the same weak
equation, and therefore the same continuous trace as the energy solution.
The spatial pairing is the true symmetric integration by parts identity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 16000000 in
theorem IsWeakEvolution.of_continuous_derivatives {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T K) (U : Trace T L²) (D : Fin 3 → Trace T L²)
    (F : ℝ → L²) (hF : ContinuousOn F (Icc 0 T))
    (hW : ∀ t : Icc (0:ℝ) T, ∀ i, IsSpatialWeakDerivative (axis i) (U t) (D i t))
    (hD : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le U)
      ((∑ i, S.principalOperator t i (D i t))+S.lower t (U t)+F t) (Icc 0 T) t) :
    S.IsWeakEvolution ⊤ (U (leftEndpoint hT.le)) (continuousTimeL2 hF) (traceToLp hT.le U) := by
  let I := Icc (0:ℝ) T
  let μ := timeMeasure T
  let u := traceExtension hT.le U
  let e (i : Fin 3) := traceExtension hT.le (D i)
  let g (t : ℝ) := (∑ i, S.principalOperator t i (e i t))+S.lower t (u t)
  let y := traceToLp hT.le U
  have hu₀ (t : ℝ) (ht : t ∈ I) : u t = U ⟨t,ht⟩ := by
    change U (projIcc 0 T hT.le t) = U ⟨t,ht⟩
    rw [projIcc_of_mem hT.le ht]
  have he₀ (i : Fin 3) (t : ℝ) (ht : t ∈ I) : e i t = D i ⟨t,ht⟩ := by
    change D i (projIcc 0 T hT.le t) = D i ⟨t,ht⟩
    rw [projIcc_of_mem hT.le ht]
  have huc : Continuous u := U.continuous.comp continuous_projIcc
  have hgc : ContinuousOn g I := (continuousOn_finsetSum _ fun i _ => (S.principalContinuous i).clm_apply
    ((D i).continuous.comp continuous_projIcc).continuousOn).add (S.lowerContinuous.clm_apply huc.continuousOn)
  have htμ : ∀ᵐ t ∂μ, t ∈ I :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  refine ⟨(mem_timeSubspace_iff ⊤ y).mpr (Eventually.of_forall fun t => Submodule.mem_top),?_⟩
  intro φ φ' dφ hφ hφ' hφT hφTop hφD hφDC
  have hφc : ContinuousOn φ I := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hTop (z : Space) (w : L²) :
      (⊤ : Submodule ℝ L²).starProjection (translateSpatialL2 z w) =
        translateSpatialL2 z ((⊤ : Submodule ℝ L²).starProjection w) := by
    simp only [Submodule.starProjection_top,id_apply]
  let B (t : ℝ) := (∑ i, (S.principalBound i * ‖dφ t i‖ +
    S.derivativeBound i*‖axis i‖*‖φ t‖))+S.lowerBound*‖φ t‖
  have hBc : ContinuousOn B I :=
    (continuousOn_finsetSum _ fun i _ => ((hφDC i).norm.const_mul (S.principalBound i)).add
      (hφc.norm.const_mul (S.derivativeBound i*‖axis i‖))).add (hφc.norm.const_mul S.lowerBound)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  obtain ⟨a,ha,_⟩ := exists_continuousTimeL2_limit_of_bounded
    (fun n => continuousOn_adjoint_path (S.regularised_continuousOn ⊤ n) hφc) (C := M)
    (fun n t ht => (S.regularisedAdjoint_norm_le ⊤ hTop n ht (hφTop t ht) (dφ t) (hφD t ht)).trans
      ((le_abs_self (B t)).trans (hM t ht)))
    (fun t ht => S.tendsto_regularisedAdjoint ⊤ hTop ht (hφTop t ht) (dφ t) (hφD t ht))
  refine ⟨a,ha,?_⟩
  let θ (t : ℝ) := ⟪u t,φ t⟫_ℝ
  let z (t : ℝ) := ⟪u t,φ' t⟫_ℝ+⟪g t+F t,φ t⟫_ℝ
  have hz (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt θ (z t) I t := by
    have h := hD ⟨t,ht⟩
    have hg : HasDerivWithinAt u (g t+F t) I t := by
      simpa only [g,hu₀ t ht,he₀ _ t ht] using h
    exact hg.inner ℝ (hφ t ht).hasDerivWithinAt
  have hzc : ContinuousOn z I := (huc.continuousOn.inner hφ').add ((hgc.add hF).inner hφc)
  have hFTC : (∫ t, z t ∂μ) = -⟪U (leftEndpoint hT.le),φ 0⟫_ℝ := by
    have h' : (∫ t in 0..T, z t) = θ T-θ 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le (huc.continuousOn.inner hφc)
      · intro t ht
        exact ((hz t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
      · exact hzc.intervalIntegrable_of_Icc hT.le
    rw [intervalIntegral.integral_of_le hT.le] at h'
    have hu : u 0 = U (leftEndpoint hT.le) := hu₀ 0 (leftEndpoint hT.le).property
    change (∫ t in Ioc (0:ℝ) T, z t) = _
    simpa only [θ,hφT,inner_zero_right,zero_sub,hu] using h'
  let φL := continuousTimeL2 hφc
  let φL' := continuousTimeL2 hφ'
  let Fₗ := continuousTimeL2 hF
  have hSum : (∫ t, z t ∂μ) =
      ⟪y,φL'⟫_ℝ+⟪y,a⟫_ℝ+⟪Fₗ,φL⟫_ℝ := by
    simp only [L2.inner_def]
    rw [← integral_add (L2.integrable_inner y φL') (L2.integrable_inner y a),
      ← integral_add ((L2.integrable_inner y φL').add (L2.integrable_inner y a)) (L2.integrable_inner Fₗ φL)]
    apply integral_congr_ae
    filter_upwards [htμ,traceToLp_ae hT.le U,continuousTimeL2_ae hφ',continuousTimeL2_ae hφc,
      continuousTimeL2_ae hF,ha] with t ht hy h' hφl hf ha'
    change y t = u t at hy
    change φL' t = φ' t at h'
    change φL t = φ t at hφl
    change Fₗ t = F t at hf
    have hm : ⟪u t,S.onSobolevTest ⊤ t (φ t) (dφ t)⟫_ℝ = ⟪g t,φ t⟫_ℝ :=
      S.inner_generator_eq ⊤ ht (by simp) (fun i => e i t) (dφ t)
        (fun i => by simpa only [hu₀ t ht,he₀ i t ht] using hW ⟨t,ht⟩ i) (hφD t ht)
    change z t = ⟪y t,φL' t⟫_ℝ+⟪y t,a t⟫_ℝ+⟪Fₗ t,φL t⟫_ℝ
    simp only [z,hy,h',hφl,hf,ha',hm,inner_add_left]
    ring
  change ⟪y,φL'⟫_ℝ+⟪y,a⟫_ℝ+⟪Fₗ,φL⟫_ℝ+⟪U (leftEndpoint hT.le),φ 0⟫_ℝ = 0
  linarith only [hFTC,hSum]

/-- The strongly resolved spatial derivatives therefore belong to the
original weak energy trajectory with its feedback. -/
theorem IsWeakEvolution.eq_trace_of_continuous_derivatives_with_feedback {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T K)
    (R : ℝ → L² →L[ℝ] L²) (hR : ContinuousOn R (Icc 0 T))
    {M : ℝ} (hM : 0 ≤ M) (hRN : ∀ t ∈ Icc 0 T, ‖R t‖ ≤ M)
    (V U : Trace T L²) (D : Fin 3 → Trace T L²)
    (F : ℝ → L²) (hF : ContinuousOn F (Icc 0 T))
    (hV : S.IsWeakEvolution ⊤ (U (leftEndpoint hT.le))
      (continuousTimeL2 hF+boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) (traceToLp hT.le V))
      (traceToLp hT.le V))
    (hW : ∀ t : Icc (0:ℝ) T, ∀ i, IsSpatialWeakDerivative (axis i) (U t) (D i t))
    (hD : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le U)
      ((∑ i, S.principalOperator t i (D i t))+(S.lower t+R t) (U t)+F t) (Icc 0 T) t) :
    V = U := by
  let S' := S.withLowerFeedback R hR hM hRN
  have hTop (z : Space) (w : L²) :
      (⊤ : Submodule ℝ L²).starProjection (translateSpatialL2 z w) =
        translateSpatialL2 z ((⊤ : Submodule ℝ L²).starProjection w) := by
    simp only [Submodule.starProjection_top,id_apply]
  have hU := IsWeakEvolution.of_continuous_derivatives hT S' U D F hF hW hD
  exact IsWeakEvolution.trace_eq_of_same_data hT hTop
    (IsWeakEvolution.source_as_feedback S ⊤ R hR hM hRN hV) hU

end ChaplyginBlowup.SymmetricSlabCoefficients
