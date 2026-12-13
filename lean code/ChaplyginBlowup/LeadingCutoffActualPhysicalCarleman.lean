import ChaplyginBlowup.LeadingCutoffMeasuredCarleman
import ChaplyginBlowup.LeadingCutoffPhysicalWindow

/-! The prescribed history and forward bounds control the literal physical
leading wave on the same closed window and at the same normalization. -/

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel DerivativeWeight

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- Use the same trace for the initial datum or prescribed history, label
Carleman estimate and Eulerian leading wave. The resulting two norms give
the purely spatial input of the closed finite-profile induction. -/
theorem exists_leadingCutoff_closedPhysicalZeroGrade_of_actualRay :
    ∃ M : ℝ, 1 ≤ M ∧
    ∀ {ℓ ν T C Kf L Qmax Amax J Bder Ader r ρ R : ℝ} (hℓ : 0 < ℓ) (hν : 0 < ν) (hν₁ : ν ≤ 1)
    (s : Icc (0 : ℝ) T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1 - C * ((s : ℝ) / Real.pi)^2)
    (hQmax : 0 ≤ Qmax) (hAmax : 0 ≤ Amax) (hJ : 0 ≤ J) (hBder : 0 ≤ Bder)
    (hAder : 0 ≤ Ader) (hr : 2 * max (M * ℓ⁻¹) (M * ν⁻¹) ≤ r)
    (q : Trace T ℝ) (hq : ∀ t, 0 < q t)
    (hqHistory : ∀ t : Icc (0 : ℝ) T, t ≤ s → q t = 1)
    {O : Set Space} (hO : IsOpen O) (hBall : Metric.closedBall 0 (ℓ / 2) ⊆ O)
    (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (V₀ H : Space → Trace T (Space →L[ℝ] Space))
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
    ∀ {μ α Δ Jdet D CQ rY rQ : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α) (hρ : 0 ≤ ρ) (hR : 0 < R)
      (hDpos : 0 ≤ D) (hCQ : 0 ≤ CQ) (hrY : 1 ≤ rY) (hrQ : 0 ≤ rQ),
    ∀ (X Y : ℝ × Space → Space) (u : Space → ℝ → Space),
    (∀ t : Icc (0 : ℝ) T, ContDiff ℝ 1 (fun y => X (t, y))) →
    (∀ t : Icc (0 : ℝ) T, ContDiff ℝ ∞ (fun y => Y (t, y))) →
    (∀ t : Icc (0 : ℝ) T, LeftInverse (fun y => Y (t, y)) (fun y => X (t, y))) →
    (∀ t : Icc (0 : ℝ) T, LeftInverse (fun y => X (t, y)) (fun y => Y (t, y))) →
    (∀ (t : Icc (0 : ℝ) T) y, ‖X (t, y) - y‖ ≤ Δ) →
    (∀ (t : Icc (0 : ℝ) T) y, |(fderiv ℝ (fun x => X (t, x)) y).det| ≤ Jdet) →
    (∀ (t : Icc (0 : ℝ) T) m, 0 < m → ∀ y,
      ‖iteratedFDeriv ℝ m (fun x => Y (t, x)) y‖ ≤ D * weight m Ader rY) →
    ContDiffOn ℝ ∞ Q O →
    (∀ y ∈ O, ∀ t : Icc (0 : ℝ) T, Q y t (W y t) = u y t) →
    (∀ (t : Icc (0 : ℝ) T) m (z : transverseLabelAngleRegion ℓ),
      ‖orderedWordJet transverseLabelAngleAxis (fun p : Space × ℝ => Q p.1 t) z.val m‖ ≤
        CQ * weight m Ader rQ) →
    let χ := ManuscriptPacketCutoff.scaledSpatialCutoff ℓ
    let f := ManuscriptPacketAngle.profile ν
    let F (p : ℝ × (Space × ℝ)) := f p.2.2 • ((μ * α * χ (Y (p.1, p.2.1))) • u (Y (p.1, p.2.1)) p.1)
    let H₀ := (3 * M^2 * ‖a₀‖) * (Real.sqrt ((transverseWeightedLabelAngleMeasure ℓ ρ R).real univ) + 1)
    let κ := (1 - C * ((s : ℝ) / Real.pi)^2) / (Kf^2 * (1 + ((s : ℝ) / Real.pi) * L)^2)
    let K := 2 * Real.sqrt s * (1 + Amax * (((s : ℝ) / Real.pi) * Qmax^2 / κ))
    let D₀ := 1 + K * (Real.sqrt s * Amax)
    let K₀ := (1 + J) * max (max 1 D₀) (2 * (K * Real.sqrt s + (T - (s : ℝ))))
    let rU := 2 * r * (1 + K₀ * Bder)
    let HU := 2 * K₀ * H₀
    let Rphys := 2 * (rY * ((D + 1) * (4 * max rQ rU) + 2) * Real.exp Ader)
    let Hphys := (Real.sqrt ((1 + Δ / R)^(2 * ρ) * Jdet) + 1) * (3 * CQ * (μ * HU))
    0 ≤ HU ∧ 0 ≤ rU ∧ 0 ≤ Hphys ∧ 1 ≤ Rphys ∧ ∀ (t : Icc (0 : ℝ) T) m,
      let w := profileSlabTimeWordJet transverseLabelAngleAxis (α * q t)⁻¹ F 0 t m
      MemLp w 2 (profileCylinderMeasure ρ R) ∧ lpNorm w 2 (profileCylinderMeasure ρ R) ≤ Hphys * weight m Ader Rphys ∧
      MemLp w ∞ (profileCylinderMeasure 0 R) ∧ lpNorm w ∞ (profileCylinderMeasure 0 R) ≤ Hphys * weight m Ader Rphys := by
  obtain ⟨M, hM, carleman⟩ := exists_leadingCutoff_parameterCarleman_of_actualRay (E := E) (F := Space)
  refine ⟨M, hM, ?_⟩
  intro ℓ ν T C Kf L Qmax Amax J Bder Ader r ρ R hℓ hν hν₁ s hC hKf hL hGap hQmax hAmax hJ hBder hAder hr
    q hq hqHistory O hO hBall Q Q₁ V₀ H A W a₀ hA hW hFrame hD hD₁ hV hH hFiber hQBound hABound hNorm
    hMean hInit hRate hT hProp hCoeff μ α Δ Jdet D CQ rY rQ hμ hα hρ hR hDpos hCQ hrY hrQ
    X Y u hX hY hYX hXY hDisp hDet hYJet hQ hRead hQJet
    χ f F H₀ κ K D₀ K₀ rU HU Rphys Hphys
  have hS : 0 ≤ (s : ℝ) := s.property.1
  have hsT : 0 ≤ T - (s : ℝ) := sub_nonneg.mpr s.property.2
  have hPi : 0 ≤ (s : ℝ) / Real.pi := div_nonneg hS Real.pi_pos.le
  have hκ : 0 < κ := by
    dsimp only [κ]
    exact div_pos hGap (mul_pos (sq_pos_of_pos hKf) (sq_pos_of_pos (by positivity)))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  have hr₀ : 0 ≤ r := (show 0 ≤ 2 * max (M * ℓ⁻¹) (M * ν⁻¹) by positivity).trans hr
  have hHU : 0 ≤ HU := by dsimp only [HU]; positivity
  have hrU : 0 ≤ rU := by dsimp only [rU]; positivity
  have hHP : 0 ≤ Hphys := by dsimp only [Hphys]; positivity
  have hrExp : 1 ≤ Real.exp Ader := Real.one_le_exp hAder
  have hMax : 0 ≤ max rQ rU := hrQ.trans (le_max_left _ _)
  have hInner : 1 ≤ (D + 1) * (4 * max rQ rU) + 2 :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (le_add_of_nonneg_left (by positivity))
  have hRP : 1 ≤ Rphys := by
    dsimp only [Rphys]
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hrY hInner) hrExp)
  have hU := (carleman (ρ := ρ) (R := R) hℓ hν hν₁ s hC hKf hL hGap hQmax hAmax hJ hBder hAder hr
    q hq hqHistory hO hBall Q Q₁ V₀ H A W a₀ hA hW hFrame hD hD₁ hV hH hFiber hQBound hABound hNorm
    hMean hInit hRate hProp hCoeff).2
  have hQSlice (t : Icc (0 : ℝ) T) : ContDiffOn ℝ ∞ (fun y => Q y t) O := by
    let ev : Trace T (E →L[ℝ] Space) →L[ℝ] (E →L[ℝ] Space) := ContinuousMap.evalCLM ℝ t
    change ContDiffOn ℝ ∞ (ev ∘ Q) O
    exact ev.contDiff.comp_contDiffOn hQ
  have hWSlice (t : Icc (0 : ℝ) T) : ContDiffOn ℝ ∞ (fun y => W y t) O := by
    let ev : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ t
    change ContDiffOn ℝ ∞ (ev ∘ W) O
    exact ev.contDiff.comp_contDiffOn hW
  refine ⟨hHU, hrU, hHP, hRP, ?_⟩
  exact leadingCutoff_closedPhysicalZeroGrade_of_coordinate hℓ hν hν₁ hμ hα.ne' hρ hR q
    (fun t => (hq t).ne') X Y hX hY hYX hXY hDisp hDet hAder hrY hrQ hrU hDpos hCQ hHU
    hYJet hO hBall Q W u hQSlice hWSlice hRead hQJet (fun t m => hU m t)

end ChaplyginBlowup.Ray
