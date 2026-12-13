import ChaplyginBlowup.TransverseCarlemanFromFrameTraces
import ChaplyginBlowup.TransversePhysicalProjectionWeight

/-! The physical frame and unprojected force data give the whole-slab
estimate of the same actual normalized transverse solution. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel DerivativeWeight

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 27000000 in
theorem exists_transverse_physicalParameterCarleman_of_frameAndForce
    {T C Kf L Qmax Q₁max J : ℝ} (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L) (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2)
    (hQmax : 0 ≤ Qmax) (hQ₁max : 0 ≤ Q₁max) (hJ : 0 ≤ J)
    {A r rf ra CQ CQ₁ HF HA : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hrf : 0 ≤ rf) (hra : 0 ≤ ra)
    (hCQ : 0 ≤ CQ) (hCQ₁ : 0 ≤ CQ₁) (hHF : 0 ≤ HF) (hHA : 0 ≤ HA)
    (q : Trace T ℝ) (hq : ∀ t, 0 < q t) (hqHistory : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1)
    {ℓ w Rw : ℝ} (hℓ : 0 < ℓ) {O : Set (Space × ℝ)} (hO : IsOpen O)
    (hCover : Metric.closedBall (0:Space) (ℓ/2) ×ˢ Icc 0 (2*Real.pi) ⊆ O)
    (Q Q₁ : Space × ℝ → Trace T (E →L[ℝ] F)) (V H : Space × ℝ → Trace T (F →L[ℝ] F))
    (f : Space × ℝ → Trace T F) (a : Space × ℝ → E)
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
    ∃ W : Space × ℝ → Trace T E, ContDiffOn ℝ ∞ W O ∧
      (∀ x ∈ O,
        (0 < (s:ℝ) → totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = (s:ℝ) • a x) ∧
        ((s:ℝ) = 0 → W x s = a x) ∧
        ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (W x))
          (B₀ x t (W x t)+g₀ x t) (Icc 0 T) (t:ℝ)) ∧
      ∀ m t, let u (z : transverseLabelAngleRegion ℓ) := (q t)⁻¹ • orderedWordJet d (fun x => W x t) (z:Space × ℝ) m
        MemLp u 2 ν₂ ∧ MemLp u ∞ νTop ∧
          lpNorm u 2 ν₂+lpNorm u ∞ νTop ≤ 2*K₀*H₀*weight m A (2*R₀*(1+K₀*Bder)) := by
  intro hT S d P B₀ g₀ ν₂ νTop src aJet hQBound hQ₁Bound hProp hQJet hSrc hAJet κ Amax K D₀ K₀ R R₀ CP Bder H₀
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hLabel (z : transverseLabelAngleRegion ℓ) : (z : Space × ℝ) ∈ S :=
    ⟨z.property.1,Ico_subset_Icc_self z.property.2⟩
  have hRegion : transverseLabelAngleRegion ℓ ⊆ O := fun x hx => hCover (hLabel ⟨x,hx⟩)
  let evalQ (t : Icc (0:ℝ) T) := ContinuousMap.evalCLM ℝ (M := E →L[ℝ] F) t
  let evalF (t : Icc (0:ℝ) T) := ContinuousMap.evalCLM ℝ (M := F) t
  have hQs (t : Icc (0:ℝ) T) : ContDiffOn ℝ ∞ (fun x => Q x t) O := by
    change ContDiffOn ℝ ∞ (evalQ t ∘ Q) O
    exact (evalQ t).contDiff.comp_contDiffOn hQ
  have hQ₁s (t : Icc (0:ℝ) T) : ContDiffOn ℝ ∞ (fun x => Q₁ x t) O := by
    change ContDiffOn ℝ ∞ (evalQ t ∘ Q₁) O
    exact (evalQ t).contDiff.comp_contDiffOn hQ₁
  have hfs (t : Icc (0:ℝ) T) : ContDiffOn ℝ ∞ (fun x => f x t) O := by
    change ContDiffOn ℝ ∞ (evalF t ∘ f) O
    exact (evalF t).contDiff.comp_contDiffOn hf
  have hInput (t : Icc (0:ℝ) T) := transversePhysical_projection_inputWeight (w := w) (Rw := Rw)
    hℓ hO hRegion (fun x => Q x t) (fun x => Q₁ x t) (fun x => f x t) (q t)⁻¹
    (hQs t) (hQ₁s t) (hfs t) hA hr hrf hCQ hCQ₁ hHF hKf
    (fun x hx => hFiber x hx t) (hQJet t) (fun m => hSrc m t)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRR₀ : R ≤ R₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR₀ : 0 < R₀ := hR.trans_le hRR₀
  have hCP : 0 ≤ CP := by dsimp only [CP]; positivity
  have hBder : 0 ≤ Bder := by dsimp only [Bder]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  have hWmono (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ R₀) : weight m A p ≤ weight m A R₀ := by
    unfold weight
    gcongr
  have hCoeff (j : ℕ) (_ : 0 < j) (t : Icc (0:ℝ) T) (z : transverseLabelAngleRegion ℓ) :
      ‖orderedWordJet d (fun x => B₀ x t) (z:Space × ℝ) j‖ ≤ Bder*weight j A R₀ :=
    ((hInput t).1 z j).trans (mul_le_mul_of_nonneg_left (hWmono j hR.le hRR₀) hBder)
  let gJet (m : ℕ) (t : Icc (0:ℝ) T) (z : transverseLabelAngleRegion ℓ) :=
    (q t)⁻¹ • orderedWordJet d (fun x => g₀ x t) (z:Space × ℝ) m
  have hData (m : ℕ) (t : Icc (0:ℝ) T) : lpNorm (aJet m) 2 ν₂+lpNorm (aJet m) ∞ νTop+
      (lpNorm (gJet m t) 2 ν₂+lpNorm (gJet m t) ∞ νTop) ≤ H₀*weight m A R₀ := by
    have hF : lpNorm (gJet m t) 2 ν₂+lpNorm (gJet m t) ∞ νTop ≤ (6*CP*HF)*weight m A (max R rf) :=
      ((hInput t).2 m).2.2
    refine (add_le_add (hAJet m) hF).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (hWmono m hra (le_max_right _ _)) hHA)
      (mul_le_mul_of_nonneg_left (hWmono m (hR.le.trans (le_max_left _ _)) (le_max_left _ _))
        (by positivity : 0 ≤ 6*CP*HF))).trans_eq ?_
    dsimp only [H₀]
    ring
  exact exists_transverse_parameterCarleman_of_frameTraces (ν₂ := ν₂) (νTop := νTop)
    s hC hKf hL hGap hQmax hQ₁max hJ hBder hH₀ hA hR₀ q hq hqHistory hO hS hCover
    Subtype.val continuous_subtype_val hLabel d Q Q₁ V H f a hQ hQ₁ hf ha hFrame hD hD₁ hV hH hFiber
    hQBound hQ₁Bound hProp hCoeff hData

end ChaplyginBlowup.Ray
