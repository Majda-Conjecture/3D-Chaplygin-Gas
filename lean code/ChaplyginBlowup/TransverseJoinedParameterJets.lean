import ChaplyginBlowup.FiniteL2ParameterTraceContinuity
import ChaplyginBlowup.FiniteL2FrozenTraceContinuity
import ChaplyginBlowup.TransverseParameterJetActivation
import ChaplyginBlowup.TransverseJoinedPrescribedMeanSlab
import ChaplyginBlowup.LinearEvolutionFiniteL2
import ChaplyginBlowup.NormalizedTraceMemLp
import ChaplyginBlowup.TransverseJointNormalizedForcing

/-! Apply both spatial estimates to the actual ordered derivatives of the
same solution and its original relative propagator. The historical and
forward estimates use the same frozen derivative source. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev EulerLinearDuhamel

variable {D E ι V : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 11800000 in
theorem joined_transverse_parameterJets_le_of_relative_propagator
    {ν₂ νTop : Measure V} [IsFiniteMeasure ν₂] [IsFiniteMeasure νTop] [IsSeparable ν₂]
    {T C K J M₂ MTop : ℝ} (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hM₂ : 0 ≤ M₂) (hMTop : 0 ≤ MTop)
    (q : Trace T ℝ) (hq : ∀ t, 0 < q t) (hqHistory : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1)
    {O L : Set D} (hO : IsOpen O) (hL : IsCompact L) (hLO : L ⊆ O)
    (label : V → D) (hLabel : Continuous label) (hLabelL : ∀ x, label x ∈ L)
    (d : ι → D) (A : D → Trace T (E →L[ℝ] E)) (W g : D → Trace T E) (a : D → E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (hg : ContDiffOn ℝ ∞ g O) (ha : ContDiffOn ℝ ∞ a O)
    (hMean : 0 < (s:ℝ) → ∀ y ∈ O,
      totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W y))) = (s:ℝ) • a y)
    (hInitial : (s:ℝ) = 0 → ∀ y ∈ O, W y s = a y)
    (hRate : ∀ y ∈ O, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) (W y))
      ((traceClmApply T (A y) (W y)+g y) t) (Icc 0 T) (t:ℝ))
    (hHistory : 0 < (s:ℝ) → ∀ (z : V) (u r : Trace (s:ℝ) E) (b : E),
      totalTimeIntegral s.property.1 (traceToLp s.property.1 u) = (s:ℝ) • b →
      (∀ t : Icc (0:ℝ) (s:ℝ), HasDerivWithinAt (traceExtension s.property.1 u)
        ((traceClmApply (s:ℝ) (restrictTrace s.property.2 (A (label z))) u+r) t) (Icc 0 (s:ℝ)) (t:ℝ)) →
      ‖u‖ ≤ C*‖b‖+K*‖traceToLp s.property.1 r‖)
    (U : ∀ z : V, Evolution T (s.property.1.trans s.property.2) (A (label z)))
    (hProp : ∀ z (r t : Icc (0:ℝ) T), s ≤ r → r ≤ t → ‖(U z).propagator t r‖ ≤ J*q t/q r)
    (m : ℕ) :
    let R (x y : D) := traceClmApply T (A y-A x) (W y)+g y
    let wJet (x : D) := finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m W O x (d ∘ w))
    let aJet (x : D) := (WithLp.toLp 2 (fun w : Fin m → ι =>
      iteratedFDerivWithin ℝ m a O x (d ∘ w)) : FiniteL2Array (Fin m → ι) E)
    let rJet (x : D) := finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m (R x) O x (d ∘ w))
    let w (t : Icc (0:ℝ) T) (z : V) := (q t)⁻¹ • wJet (label z) t
    let f (t : Icc (0:ℝ) T) (z : V) := (q t)⁻¹ • rJet (label z) t
    (∀ t, lpNorm (f t) 2 ν₂ ≤ M₂) →
    (∀ t, MemLp (f t) ∞ νTop ∧ lpNorm (f t) ∞ νTop ≤ MTop) →
    ∀ t, MemLp (w t) 2 ν₂ ∧ MemLp (w t) ∞ νTop ∧
      lpNorm (w t) 2 ν₂+lpNorm (w t) ∞ νTop ≤ (1+J)*(
        max 1 C*(lpNorm (aJet ∘ label) 2 ν₂+lpNorm (aJet ∘ label) ∞ νTop)+
        (K*Real.sqrt s+ (T-(s:ℝ)))*(M₂+MTop)) := by
  intro R wJet aJet rJet w f hM2 hMinf
  let hT := s.property.1.trans s.property.2
  let F := FiniteL2Array (Fin m → ι) E
  let B (z : V) := Evolution.finiteL2Coefficient (Fin m → ι) (A (label z))
  let U' (z : V) : Evolution T hT (B z) := (U z).onFiniteL2 (Fin m → ι)
  have hC' : 0 ≤ max 1 C := hC.trans (le_max_right _ _)
  have hLabelO (z : V) : label z ∈ O := hLO (hLabelL z)
  have hLocal (z : V) : ‖restrictTrace s.property.2 (wJet (label z))‖ ≤
      max 1 C*‖aJet (label z)‖+K*‖traceToLp s.property.1 (restrictTrace s.property.2 (rJet (label z)))‖ :=
    norm_restrictTrace_parameterJets_le_of_activation hT s hC hK hO.uniqueDiffOn (hLabelO z)
      A W g a hA hW hg ha hMean hInitial hRate (fun hs => hHistory hs z) m d
  let E₀ : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ s
  have hStart : ContDiffOn ℝ ∞ (E₀ ∘ W) O := E₀.contDiff.comp_contDiffOn hW
  have hJetRate (z : V) (t : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension hT (wJet (label z)))
      (B z t (wJet (label z) t)+rJet (label z) t) (Icc 0 T) (t:ℝ) := by
    have h := finiteL2Trace_anchored_parameterJets hT s hO.uniqueDiffOn A (E₀ ∘ W) g W
      hA hStart hg hW (fun _ _ => rfl) hRate (hLabelO z) m d
    exact h.2 t
  have hRel (z : V) (r t : Icc (0:ℝ) T) (hsr : s ≤ r) (hrt : r ≤ t) :
      ‖(U' z).propagator t r‖ ≤ J*q t/q r :=
    (Evolution.norm_onFiniteL2_propagator_le (Fin m → ι) (U z) r t).trans (hProp z r t hsr hrt)
  have hAJet : ContinuousOn aJet O := continuousOn_finiteL2_parameterJets hO.uniqueDiffOn d a ha m
  have hWJet : ContinuousOn wJet O := continuousOn_finiteL2Trace_parameterJets hO.uniqueDiffOn d W hW m
  have hRJet : ContinuousOn rJet O := continuousOn_finiteL2Trace_frozen_forcing hO d A W g hA hW hg m
  obtain ⟨Amax, hAmax⟩ := hL.exists_bound_of_continuousOn (hAJet.mono hLO)
  have hData (ν : Measure V) [IsFiniteMeasure ν] (p : ℝ≥0∞) : MemLp (aJet ∘ label) p ν :=
    MemLp.of_bound (hAJet.comp_continuous hLabel hLabelO).aestronglyMeasurable Amax
      (Eventually.of_forall fun z => hAmax _ (hLabelL z))
  have hWM (ν : Measure V) (t : Icc (0:ℝ) T) : AEStronglyMeasurable (fun z => wJet (label z) t) ν :=
    ((ContinuousMap.evalCLM ℝ t : Trace T F →L[ℝ] F).continuous.comp
      (hWJet.comp_continuous hLabel hLabelO)).aestronglyMeasurable
  let G (z : ℝ × V) := (traceExtension hT q z.1)⁻¹ • traceExtension hT (rJet (label z.2)) z.1
  have hG_eq (r : ℝ) (z : V) : G (r,z) = f (projIcc 0 T hT r) z := rfl
  have hG₂ : MemLp G 2 ((volume.restrict (Icc (0:ℝ) T)).prod ν₂) := by
    let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) T)
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
    exact memLp_joint_normalized_traceExtension_of_compact_labels (μ := μ) (ν := ν₂)
      2 hT q hq hL label hLabel hLabelL rJet (hRJet.mono hLO)
  have hV₂ (r : ℝ) : lpNorm (fun z => G (r,z)) 2 ν₂ ≤ M₂ := by
    simpa only [hG_eq] using hM2 (projIcc 0 T hT r)
  have hGcont : Continuous G :=
    continuous_joint_normalized_finiteL2Trace_frozen_forcing hT q hq hO label hLabel hLabelO d A W g hA hW hg m
  have hGTop : ∀ᵐ z ∂((volume.restrict (Icc (0:ℝ) T)).prod νTop), ‖G z‖ ≤ MTop := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hGcont.norm.measurable measurable_const)).mpr
    exact Eventually.of_forall fun r => (ae_le_lpNorm_exponent_top (hMinf (projIcc 0 T hT r)).1).mono
      fun z hz => (congrArg norm (hG_eq r z)).trans_le (hz.trans (hMinf (projIcc 0 T hT r)).2)
  let rm : Trace T F →L[ℝ] TimeL2 (s:ℝ) F :=
    (traceToLp s.property.1).comp (restrictTrace s.property.2)
  have hRM : AEStronglyMeasurable (fun z => ‖rm (rJet (label z))‖) νTop :=
    (rm.continuous.comp (hRJet.comp_continuous hLabel hLabelO)).norm.aestronglyMeasurable
  have h₂ := joinedPrescribedMean_l2_of_normalizedTrace s hC' hK hJ hM₂ B U' (wJet ∘ label) (rJet ∘ label)
    (aJet ∘ label) q hq hqHistory hLocal hJetRate hRel (hData ν₂ 2) (hWM ν₂) hG₂ hV₂
  have hTop := joinedPrescribedMean_essSup_of_normalizedTrace s hC' hK hJ hMTop B U' (wJet ∘ label) (rJet ∘ label)
    (aJet ∘ label) q hq hqHistory hLocal hJetRate hRel (hData νTop ∞) (hWM νTop) hRM hGTop
  intro t
  refine ⟨(h₂ t).1, (hTop t).1, (add_le_add (h₂ t).2 (hTop t).2).trans_eq ?_⟩
  ring

end ChaplyginBlowup.Ray
