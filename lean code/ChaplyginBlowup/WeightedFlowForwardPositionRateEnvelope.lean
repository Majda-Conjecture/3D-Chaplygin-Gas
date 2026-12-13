import ChaplyginBlowup.WeightedFlowCompositionOrderEnvelope
import ChaplyginBlowup.ClosedSlabFlowSecondTimeRates

/-! The actual forward position rates are the velocity and material
acceleration evaluated at the same closed particle position. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 9500000 in
theorem closedSlabFlow_forwardPositionRates_orderEnvelope
    {T : ℝ} {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v) (hv : ContDiff ℝ 2 v)
    {C G : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G) (μ : Measure Space) :
    let I := Icc (0:ℝ) T
    let Y (t : ℝ) (x : Space) := X (t,x)
    let w (t : ℝ) (x : Space) := v (t,x)
    let f (t : ℝ) (x : Space) := materialDerivative v v (t,x)
    let X₁ (t : ℝ) := w t ∘ Y t
    let X₂ (t : ℝ) := f t ∘ Y t
    (∀ t : I, ContDiff ℝ ∞ (Y t) ∧ ContDiff ℝ ∞ (w t) ∧ ContDiff ℝ ∞ (f t)) →
    (∀ t : I, μ.map (Y t) ≤ ENNReal.ofReal (Real.exp (C*G)) • μ) →
    (∀ (t : I) (m : ℕ), 0 < m → ∀ x, ‖iteratedFDeriv ℝ m (Y t) x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    (∀ (t : I) (m : ℕ), let B := ENNReal.ofReal (Real.exp (C*G*((m:ℝ)+1)^16))
      eLpNorm (iteratedFDeriv ℝ m (w t)) 2 μ ≤ B ∧ eLpNorm (iteratedFDeriv ℝ m (f t)) 2 μ ≤ B) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)-x) (X₁ t x) I t ∧
      HasDerivWithinAt (fun s => X₁ s x) (X₂ t x) I t) ∧
    ∀ (t : I) (m : ℕ), let B := ENNReal.ofReal (Real.exp (((2:ℝ)^17+7)*C*G*((m:ℝ)+1)^16))
      eLpNorm (iteratedFDeriv ℝ m (X₁ t)) 2 μ ≤ B ∧ eLpNorm (iteratedFDeriv ℝ m (X₂ t)) 2 μ ≤ B := by
  intro I Y w f X₁ X₂ hS hMap hY hRead
  refine ⟨fun t x => ⟨(hFlow.path_rate t x).sub_const x,(hFlow.second_time_rates hv t x).1⟩,?_⟩
  intro t m B
  obtain ⟨hYt,hwt,hft⟩ := hS t
  exact ⟨weightedFlow_spatialJets_comp_orderEnvelope hYt hwt μ hC hG (hMap t) (hY t) (fun m => (hRead t m).1) m,
    weightedFlow_spatialJets_comp_orderEnvelope hYt hft μ hC hG (hMap t) (hY t) (fun m => (hRead t m).2) m⟩

end ChaplyginBlowup.Acoustic
