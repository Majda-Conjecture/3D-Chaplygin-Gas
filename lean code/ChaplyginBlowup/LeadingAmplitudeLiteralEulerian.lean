import ChaplyginBlowup.LeadingAmplitudeEulerianCutoff
import ChaplyginBlowup.ManuscriptPacketCutoffs

/-! The Eulerian leading amplitude in the finite expansion uses the
literal cutoff, original scalar factor and the same reflected flow. -/

noncomputable section

open Set Filter InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12000000 in
theorem leadingAmplitude_eulerian_manuscriptCutoff_of_actualRay
    {T ℓ μ α : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {O : Set Space} {m₀ : Space} (hO : IsOpen O)
    (hBall : Metric.closedBall 0 (ℓ / 2) ⊆ O)
    (X Y v b : SpaceTime → Space) (u : Space → ℝ → Space)
    (hFlow : ClosedSlabFlowRegularity T X v)
    (hY : ContDiffOn ℝ ∞ Y (Icc 0 T ×ˢ (univ : Set Space)))
    (hSmooth : ContDiffOn ℝ ∞ (fun p : SpaceTime => u p.2 p.1) (Icc 0 T ×ˢ O))
    (hYX : ∀ t ∈ Icc 0 T, ∀ y, Y (t, X (t, y)) = y)
    (hXY : ∀ t ∈ Icc 0 T, ∀ x, X (t, Y (t, x)) = x)
    (hCov : ∀ y ∈ O, ∀ t ∈ Icc 0 T, b (t, X (t, y)) = transportedPhaseCovector X m₀ (t, y))
    (hRate : ∀ y ∈ O, ∀ t ∈ Icc 0 T,
      let p := (t, X (t, y))
      ⟪b p, u y t⟫ = 0 ∧ HasDerivWithinAt (u y)
        (Ray.amplitudeRhs (velocityJacobian v p) (transportedPhaseCovector X m₀ (t, y)) (u y t))
        (Icc 0 T) t) :
    let χ := ManuscriptPacketCutoff.scaledSpatialCutoff ℓ
    let K := Metric.closedBall (0 : Space) (3 * ℓ / 8)
    let a (p : SpaceTime) := (μ * α * χ (Y p)) • u (Y p) p.1
    ContDiffOn ℝ ∞ a (Icc 0 T ×ˢ (univ : Set Space)) ∧
    (∀ p ∈ Icc 0 T ×ˢ (univ : Set Space), ⟪b p, a p⟫ = 0) ∧
    (∀ p ∈ Ioo 0 T ×ˢ (univ : Set Space),
      materialDerivative v a p = Ray.amplitudeRhs (velocityJacobian v p) (b p) (a p)) ∧
    (∀ t ∈ Icc 0 T, ∀ y ∉ K, a (t, X (t, y)) = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ y, a (t, X (t, y)) = (μ * α * χ y) • u y t) ∧
    ((∀ t ∈ Icc 0 T, ∀ x, Y (t, -x) = -Y (t, x)) →
      (∀ t ∈ Icc 0 T, ∀ y ∈ K, u (-y) t = u y t) →
      ∀ t ∈ Icc 0 T, ∀ x, a (t, -x) = a (t, x)) := by
  intro χ K a
  let cutoff (y : Space) := μ * α * χ y
  obtain ⟨hχ, hEven, _, hχSupp⟩ := ManuscriptPacketCutoff.scaledSpatialCutoff_properties hℓ
  change ContDiff ℝ ∞ χ at hχ
  change Function.Even χ at hEven
  change tsupport χ ⊆ K at hχSupp
  have hK : K ⊆ Metric.closedBall 0 (ℓ / 2) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hCutoff : ContDiff ℝ ∞ cutoff := contDiff_const.mul hχ
  have hCutoffSupp : tsupport cutoff ⊆ K := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    apply hχSupp
    apply subset_tsupport
    intro hz
    exact hx (by simp [cutoff, hz])
  obtain ⟨ha, hPerp, hEq, hSupp⟩ := leadingAmplitude_eulerian_cutoff_of_actualRay hT hO (hK.trans hBall)
    X Y v b cutoff u hFlow hY hCutoff hCutoffSupp hSmooth hYX hXY hCov hRate
  refine ⟨ha, hPerp, hEq, hSupp, ?_, ?_⟩
  · intro t ht y
    change (μ * α * χ (Y (t, X (t, y)))) • u (Y (t, X (t, y))) t = _
    rw [hYX t ht y]
  · intro hYOdd huEven t ht x
    change (μ * α * χ (Y (t, -x))) • u (Y (t, -x)) t =
      (μ * α * χ (Y (t, x))) • u (Y (t, x)) t
    rw [hYOdd t ht x, hEven (Y (t, x))]
    by_cases hz : χ (Y (t, x)) = 0
    · simp [hz]
    · rw [huEven t ht _ (hχSupp (subset_tsupport χ hz))]

end ChaplyginBlowup.Acoustic
