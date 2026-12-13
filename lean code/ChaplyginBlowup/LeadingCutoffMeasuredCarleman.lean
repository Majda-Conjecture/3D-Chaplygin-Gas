import ChaplyginBlowup.LeadingCutoffTrace
import ChaplyginBlowup.LeadingCarlemanFromActualTrace
import ChaplyginBlowup.LeadingPacketDatumMeasured

/-! Apply the history and forward estimates to the same ray after
multiplying by the literal packet cutoff and periodic angular factor. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel DerivativeWeight

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 25000000 in
theorem exists_leadingCutoff_parameterCarleman_of_actualRay :
    ∃ M : ℝ, 1 ≤ M ∧
    ∀ {ℓ ν T C Kf L Qmax Amax J Bder Ader r ρ R : ℝ} (hℓ : 0 < ℓ) (hν : 0 < ν) (hν₁ : ν ≤ 1)
    (s : Icc (0 : ℝ) T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1 - C * ((s : ℝ) / Real.pi)^2)
    (hQmax : 0 ≤ Qmax) (hAmax : 0 ≤ Amax) (hJ : 0 ≤ J) (hBder : 0 ≤ Bder)
    (hAder : 0 ≤ Ader) (hr : 2 * max (M * ℓ⁻¹) (M * ν⁻¹) ≤ r)
    (q : Trace T ℝ) (hq : ∀ t, 0 < q t)
    (hqHistory : ∀ t : Icc (0 : ℝ) T, t ≤ s → q t = 1)
    {O : Set Space} (hO : IsOpen O) (hBall : Metric.closedBall 0 (ℓ / 2) ⊆ O)
    (Q Q₁ : Space → Trace T (E →L[ℝ] F)) (V₀ H : Space → Trace T (F →L[ℝ] F))
    (A : Space → Trace T (E →L[ℝ] E)) (W : Space → Trace T E) (a₀ : E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O)
    (hFrame : ∀ x ∈ O, ∀ (t : Icc (0 : ℝ) T), t ≤ s → Q₁ x t = (V₀ x t).comp (Q x t))
    (hD : ∀ x ∈ O, ∀ (t : Icc (0 : ℝ) T), t ≤ s → HasDerivWithinAt
      (traceExtension (s.property.1.trans s.property.2) (Q x)) (Q₁ x t) (Icc 0 T) (t : ℝ))
    (hD₁ : ∀ x ∈ O, ∀ t ∈ Ioo 0 (s : ℝ),
      HasDerivAt (traceExtension (s.property.1.trans s.property.2) (Q₁ x))
        (-((traceExtension (s.property.1.trans s.property.2) (H x) t).comp
          (traceExtension (s.property.1.trans s.property.2) (Q x) t))) t)
    (hV : ∀ x ∈ O, ∀ (t : Icc (0 : ℝ) T), t ≤ s → ‖V₀ x t‖ ≤ L)
    (hH : ∀ x ∈ O, ∀ (t : Icc (0 : ℝ) T), t ≤ s → ∀ z, ⟪H x t z, z⟫ ≤ C * ‖z‖^2)
    (hFiber : ∀ x ∈ O, ∀ (t : Icc (0 : ℝ) T) z, ‖z‖ ≤ Kf * ‖Q x t z‖)
    (hQBound : ∀ x ∈ Metric.closedBall 0 (ℓ / 2), ‖Q x‖ ≤ Qmax)
    (hABound : ∀ x ∈ Metric.closedBall 0 (ℓ / 2), ‖A x‖ ≤ Amax)
    (hNorm : ∀ x ∈ O, ∀ t : Icc (0 : ℝ) T,
      A x t = -(2 : ℝ) • ((Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint).comp (Q₁ x t))
    (hMean : 0 < (s : ℝ) → ∀ x ∈ O,
      totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = (s : ℝ) • a₀)
    (hInit : (s : ℝ) = 0 → ∀ x ∈ O, W x s = a₀)
    (hRate : ∀ x ∈ O, ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt
      (traceExtension (s.property.1.trans s.property.2) (W x)) (A x t (W x t)) (Icc 0 T) (t : ℝ)),
    let hT := s.property.1.trans s.property.2
    (∀ x ∈ Metric.closedBall 0 (ℓ / 2), ∀ U : Evolution T hT (A x),
      ∀ l t : Icc (0 : ℝ) T, s ≤ l → l ≤ t → ‖U.propagator t l‖ ≤ J * q t / q l) →
    (∀ j > 0, ∀ (t : Icc (0 : ℝ) T) (p : transverseLabelAngleRegion ℓ),
      ‖orderedWordJet transverseLabelAngleAxis (fun z : Space × ℝ => A z.1 t) p.val j‖ ≤ Bder * weight j Ader r) →
    let χ := ManuscriptPacketCutoff.scaledSpatialCutoff ℓ
    let f := ManuscriptPacketAngle.profile ν
    let U (p : Space × ℝ) := (χ p.1 * f p.2) • W p.1
    let μ₂ := transverseWeightedLabelAngleMeasure ℓ ρ R
    let μTop := transverseLabelAngleMeasure ℓ
    let H₀ := (3 * M^2 * ‖a₀‖) * (Real.sqrt (μ₂.real univ) + 1)
    let κ := (1 - C * ((s : ℝ) / Real.pi)^2) / (Kf^2 * (1 + ((s : ℝ) / Real.pi) * L)^2)
    let K := 2 * Real.sqrt s * (1 + Amax * (((s : ℝ) / Real.pi) * Qmax^2 / κ))
    let D₀ := 1 + K * (Real.sqrt s * Amax)
    let K₀ := (1 + J) * max (max 1 D₀) (2 * (K * Real.sqrt s + (T - (s : ℝ))))
    ContDiffOn ℝ ∞ U (O ×ˢ univ) ∧ ∀ m t,
      let w (p : transverseLabelAngleRegion ℓ) :=
        (q t)⁻¹ • orderedWordJet transverseLabelAngleAxis (fun z => U z t) p.val m
      MemLp w 2 μ₂ ∧ MemLp w ∞ μTop ∧
        lpNorm w 2 μ₂ + lpNorm w ∞ μTop ≤ 2 * K₀ * H₀ * weight m Ader (2 * r * (1 + K₀ * Bder)) := by
  obtain ⟨M, hM, hDatum⟩ := exists_leadingPacket_prescribedDatum_measured_weight (E := E)
  refine ⟨M, hM, ?_⟩
  intro ℓ ν T C Kf L Qmax Amax J Bder Ader r ρ R hℓ hν hν₁ s hC hKf hL hGap hQmax hAmax hJ hBder hAder hr
    q hq hqHistory O hO hBall Q Q₁ V₀ H A W a₀ hA hW hFrame hD hD₁ hV hH hFiber hQBound hABound hNorm
    hMean hInit hRate hT hProp hCoeff χ f U μ₂ μTop H₀ κ K D₀ K₀
  let S : Set (Space × ℝ) := Metric.closedBall 0 (ℓ / 2) ×ˢ Icc 0 (2 * Real.pi)
  let a (p : Space × ℝ) := (χ p.1 * f p.2) • a₀
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hSO : S ⊆ O ×ˢ (univ : Set ℝ) := fun p hp => ⟨hBall hp.1, mem_univ p.2⟩
  have hLabel (p : transverseLabelAngleRegion ℓ) : p.val ∈ S :=
    ⟨p.property.1, Ico_subset_Icc_self p.property.2⟩
  have hχ : ContDiff ℝ ∞ χ := (ManuscriptPacketCutoff.scaledSpatialCutoff_properties hℓ).1
  have hf : ContDiff ℝ ∞ f := ManuscriptPacketAngle.profile_smooth hν hν₁
  let u (x : Space) (t : ℝ) := traceExtension hT (Q x) t (traceExtension hT (W x) t)
  have hRead (x : Space) (_ : x ∈ O) (t : Icc (0 : ℝ) T) : Q x t (W x t) = u x t := by
    simp only [u, traceExtension, projIcc_of_mem hT t.property]
  obtain ⟨hU, ha, hMean', hInit', hRate', _⟩ :=
    leadingCutoffTrace_same_prepared_history s Q A W u a₀ χ f hW hχ hf hRead hMean hInit hRate
  have hMPos : 0 < M := zero_lt_one.trans_le hM
  have hrPos : 0 < r := (by positivity : 0 < 2 * max (M * ℓ⁻¹) (M * ν⁻¹)).trans_le hr
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  have hLift : ContDiffOn ℝ ∞ (fun p : Space × ℝ => A p.1) (O ×ˢ (univ : Set ℝ)) :=
    hA.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  refine ⟨hU, ?_⟩
  have hb := leading_parameterCarleman_of_actualTrace (ν₂ := μ₂) (νTop := μTop)
    s hC hKf hL hGap hQmax hAmax hJ hBder hH₀ hAder hrPos q hq hqHistory
    (hO.prod isOpen_univ) hS hSO Subtype.val continuous_subtype_val hLabel transverseLabelAngleAxis
    (fun p => Q p.1) (fun p => Q₁ p.1) (fun p => V₀ p.1) (fun p => H p.1) (fun p => A p.1) U a
    hLift hU ha
    (fun p hp => hFrame p.1 hp.1) (fun p hp => hD p.1 hp.1) (fun p hp => hD₁ p.1 hp.1)
    (fun p hp => hV p.1 hp.1) (fun p hp => hH p.1 hp.1) (fun p hp => hFiber p.1 hp.1)
    (fun p hp => hQBound p.1 hp.1) (fun p hp => hABound p.1 hp.1) (fun p hp => hNorm p.1 hp.1)
    hMean' hInit' (fun p hp t => by
      simpa only [traceClmApply_apply] using hRate' p hp t)
    (fun p hp => hProp p.1 hp.1) hCoeff
    (fun m => (hDatum hℓ hν hν₁ a₀ (ρ := ρ) (R := R) hAder hr m).2.2)
  exact hb

end ChaplyginBlowup.Ray
