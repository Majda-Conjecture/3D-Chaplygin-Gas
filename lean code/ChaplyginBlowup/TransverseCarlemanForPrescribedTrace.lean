import ChaplyginBlowup.TransversePhysicalCarlemanFromInputs
import ChaplyginBlowup.TransversePhysicalAmplitudeWeight
import ChaplyginBlowup.TransverseSameFrameTraceUniqueness

/-! The weighted historical and forward estimate applies to the prescribed
transverse trace on which the physical profile is already based. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel DerivativeWeight

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 16000000 in
theorem transverse_physicalParameterCarleman_of_prescribedTrace
    {T C Kf L Qmax Q₁max J : ℝ} (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L) (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2)
    (hQmax : 0 ≤ Qmax) (hQ₁max : 0 ≤ Q₁max) (hJ : 0 ≤ J)
    {A r rf ra CQ CQ₁ HF HA : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hrf : 0 ≤ rf) (hra : 0 ≤ ra)
    (hCQ : 0 ≤ CQ) (hCQ₁ : 0 ≤ CQ₁) (hHF : 0 ≤ HF) (hHA : 0 ≤ HA)
    (q : Trace T ℝ) (hq : ∀ t, 0 < q t) (hqHistory : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1)
    {ℓ w Rw : ℝ} (hℓ : 0 < ℓ) {O : Set (Space × ℝ)} (hO : IsOpen O)
    (hCover : Metric.closedBall (0:Space) (ℓ/2) ×ˢ Icc 0 (2*Real.pi) ⊆ O)
    (Q Q₁ : Space × ℝ → Trace T (E →L[ℝ] F)) (V H : Space × ℝ → Trace T (F →L[ℝ] F))
    (f : Space × ℝ → Trace T F) (a : Space × ℝ → E) (W : Space × ℝ → Trace T E)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O)
    (hf : ContDiffOn ℝ ∞ f O) (ha : ContDiffOn ℝ ∞ a O)
    (hFrame : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → Q₁ x t = (V x t).comp (Q x t))
    (hD : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → HasDerivWithinAt
      (traceExtension (s.property.1.trans s.property.2) (Q x)) (Q₁ x t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ x ∈ O, ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension (s.property.1.trans s.property.2) (Q₁ x))
      (-((traceExtension (s.property.1.trans s.property.2) (H x) t).comp
        (traceExtension (s.property.1.trans s.property.2) (Q x) t))) t)
    (hV : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ‖V x t‖ ≤ L)
    (hH : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ y, ⟪H x t y,y⟫ ≤ C*‖y‖^2)
    (hFiber : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T) y, ‖y‖ ≤ Kf*‖Q x t y‖) :
    let hT := s.property.1.trans s.property.2
    let S := Metric.closedBall (0:Space) (ℓ/2) ×ˢ Icc 0 (2*Real.pi)
    let d := transverseLabelAngleAxis
    let P (x : Space × ℝ) (t : Icc (0:ℝ) T) := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
    let B₀ (x : Space × ℝ) (t : Icc (0:ℝ) T) := -(2:ℝ) • (P x t).comp (Q₁ x t)
    let g₀ (x : Space × ℝ) (t : Icc (0:ℝ) T) := P x t (f x t)
    let ν₂ := transverseWeightedLabelAngleMeasure ℓ w Rw
    let νTop := transverseLabelAngleMeasure ℓ
    let src (m : ℕ) (t : Icc (0:ℝ) T) (z : transverseLabelAngleRegion ℓ) :=
      (q t)⁻¹ • orderedWordJet d (fun x => f x t) (z:Space × ℝ) m
    let aJet (m : ℕ) (z : transverseLabelAngleRegion ℓ) := orderedWordJet d a (z:Space × ℝ) m
    (∀ x ∈ S, ‖Q x‖ ≤ Qmax) → (∀ x ∈ S, ‖Q₁ x‖ ≤ Q₁max) →
    (∀ x ∈ S, ∀ (B : Trace T (E →L[ℝ] E)) (U : Evolution T hT B), (∀ t, B t = B₀ x t) →
      ∀ l t : Icc (0:ℝ) T, s ≤ l → l ≤ t → ‖U.propagator t l‖ ≤ J*q t/q l) →
    (∀ (t : Icc (0:ℝ) T) (z : transverseLabelAngleRegion ℓ) m,
      ‖orderedWordJet d (fun x => Q x t) (z:Space × ℝ) m‖ ≤ CQ*weight m A r ∧
      ‖orderedWordJet d (fun x => Q₁ x t) (z:Space × ℝ) m‖ ≤ CQ₁*weight m A r) →
    (∀ m t, MemLp (src m t) 2 ν₂ ∧ MemLp (src m t) ∞ νTop ∧
      lpNorm (src m t) 2 ν₂+lpNorm (src m t) ∞ νTop ≤ HF*weight m A rf) →
    (∀ m, lpNorm (aJet m) 2 ν₂+lpNorm (aJet m) ∞ νTop ≤ HA*weight m A ra) →
    let κ := (1-C*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*L)^2)
    let Amax := 2*Kf*Q₁max
    let K := 2*Real.sqrt s*(1+Amax*(((s:ℝ)/Real.pi)*Qmax^2/κ))
    let D₀ := 1+K*(Real.sqrt s*Amax)
    let K₀ := (1+J)*max (max 1 D₀) (2*(K*Real.sqrt s+(T-(s:ℝ))))
    let R := 16*r*(1+3*Kf^2*CQ^2)
    let R₀ := max (max R rf) ra
    let CP := 6*Kf^2*CQ
    let Bder := 6*CP*CQ₁
    let H₀ := HA+6*CP*HF
    (∀ x ∈ O,
        (0 < (s:ℝ) → totalTimeIntegral s.property.1
          (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = (s:ℝ) • a x) ∧
        ((s:ℝ) = 0 → W x s = a x) ∧
        ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (W x))
          (B₀ x t (W x t)+g₀ x t) (Icc 0 T) (t:ℝ)) →
    let rW := 2*R₀*(1+K₀*Bder)
    let HW := 2*K₀*H₀
    let physical (x : Space × ℝ) (t : Icc (0:ℝ) T) := Q x t (W x t)
    ContDiffOn ℝ ∞ W O ∧
      (∀ m t, let u (z : transverseLabelAngleRegion ℓ) := (q t)⁻¹ • orderedWordJet d (fun x => W x t) (z:Space × ℝ) m
        MemLp u 2 ν₂ ∧ MemLp u ∞ νTop ∧ lpNorm u 2 ν₂+lpNorm u ∞ νTop ≤ HW*weight m A rW) ∧
      ∀ m t, let u (z : transverseLabelAngleRegion ℓ) := (q t)⁻¹ • orderedWordJet d (fun x => physical x t) (z:Space × ℝ) m
        MemLp u 2 ν₂ ∧ MemLp u ∞ νTop ∧
          lpNorm u 2 ν₂+lpNorm u ∞ νTop ≤ (6*CQ*HW)*weight m A (max r rW) := by
  intro hT S d P B₀ g₀ ν₂ νTop src aJet hQBound hQ₁Bound hProp hQJet hSrc hAJet κ Amax K D₀ K₀ R R₀ CP Bder H₀ hW rW HW physical
  obtain ⟨W', hW', hSolved, hBudget⟩ := exists_transverse_physicalParameterCarleman_of_frameAndForce
    s hC hKf hL hGap hQmax hQ₁max hJ hA hr hrf hra hCQ hCQ₁ hHF hHA q hq hqHistory
    hℓ hO hCover Q Q₁ V H f a hQ hQ₁ hf ha hFrame hD hD₁ hV hH hFiber
    hQBound hQ₁Bound hProp hQJet hSrc hAJet
  have hSame : EqOn W W' O := fun x hx =>
    transverseTrace_eq_of_same_frame_force s hC hKf hL hGap (Q x) (Q₁ x) (V x) (H x) (f x) (a x)
      (W x) (W' x) (hFrame x hx) (hD x hx) (hD₁ x hx) (hV x hx) (hH x hx) (hFiber x hx)
      (hW x hx) (hSolved x hx)
  have hRegion : transverseLabelAngleRegion ℓ ⊆ O := fun _ hz => hCover ⟨hz.1,Ico_subset_Icc_self hz.2⟩
  let Jw (m : ℕ) (t : Icc (0:ℝ) T) (z : transverseLabelAngleRegion ℓ) :=
    (q t)⁻¹ • orderedWordJet d (fun x => W x t) (z:Space × ℝ) m
  have hBound (m : ℕ) (t : Icc (0:ℝ) T) : MemLp (Jw m t) 2 ν₂ ∧ MemLp (Jw m t) ∞ νTop ∧
      lpNorm (Jw m t) 2 ν₂+lpNorm (Jw m t) ∞ νTop ≤ HW*weight m A rW := by
    have hU : Jw m t = (fun z : transverseLabelAngleRegion ℓ =>
        (q t)⁻¹ • orderedWordJet d (fun x => W' x t) (z:Space × ℝ) m) := by
      funext z
      have hz : (z:Space × ℝ) ∈ O := hRegion z.property
      apply congrArg ((q t)⁻¹ • ·)
      apply PiLp.ext
      intro word
      exact orderedDerivative_congr hO _ (fun x hx => congrArg (fun w : Trace T E => w t) (hSame hx)) hz
    rw [hU]
    exact hBudget m t
  have hWSmooth : ContDiffOn ℝ ∞ W O := hW'.congr hSame
  refine ⟨hWSmooth,hBound,?_⟩
  have hs : 0 ≤ (s:ℝ) := s.property.1
  have hForward : 0 ≤ T-(s:ℝ) := sub_nonneg.mpr s.property.2
  have hκ : 0 < κ := div_pos hGap (by positivity)
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀,D₀,K,Amax]; positivity
  have hBder : 0 ≤ Bder := by dsimp only [Bder,CP]; positivity
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀,R]; positivity
  have hrW : 0 ≤ rW := by dsimp only [rW]; positivity
  have hHW : 0 ≤ HW := by dsimp only [HW,H₀,CP]; positivity
  exact (transversePhysical_frameReadout_orderedWeight hO hRegion Q W q hQ hWSmooth
    hA hr.le hrW hCQ hHW (fun t z m => (hQJet t z m).1) hBound).2

end ChaplyginBlowup.Ray
