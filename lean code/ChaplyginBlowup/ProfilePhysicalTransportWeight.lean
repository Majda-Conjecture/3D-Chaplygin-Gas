import ChaplyginBlowup.ProfileLabelExtensionWeight
import ChaplyginBlowup.ProfileInverseFlowCarleman

/-! Keep the exact profile, extend it off its label support, and read it
along the same inverse flow with the original physical weighted norms. -/

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 13000000 in
theorem physicalProfile_of_inverseFlow_zeroExtension_le_weight {X Y : Space → Space}
    (hY : ContDiff ℝ ∞ Y) (hX : ContDiff ℝ 1 X) (hYX : LeftInverse Y X) (hXY : LeftInverse X Y)
    {ℓ a R Δ J : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hDisp : ∀ y, ‖X y-y‖ ≤ Δ) (hDet : ∀ y, |(fderiv ℝ X y).det| ≤ J)
    {A r s D H : ℝ} (hA : 0 ≤ A) (hr : 1 ≤ r) (hs : 0 ≤ s) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hYJet : ∀ n > 0, ∀ x, ‖iteratedFDeriv ℝ n Y x‖ ≤ D*weight n A r)
    {O : Set (Space × ℝ)} {K : Set Space} (hO : IsOpen O) (hK : IsClosed K)
    (hBall : K ⊆ Metric.closedBall 0 (ℓ/2)) (hKO : K ×ˢ (univ : Set ℝ) ⊆ O)
    (hRegion : transverseLabelAngleRegion ℓ ⊆ O) (u : Space × ℝ → E) (hu : ContDiffOn ℝ ∞ u O)
    (hZero : ∀ x ∈ O, x.1 ∉ K → u x = 0) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hU : ∀ m, let jet (z : transverseLabelAngleRegion ℓ) := orderedWordJet transverseLabelAngleAxis u (z:Space × ℝ) m
      MemLp jet p (transverseWeightedLabelAngleMeasure ℓ a R) ∧
      lpNorm jet p (transverseWeightedLabelAngleMeasure ℓ a R) ≤ H*weight m A s) :
    let V := O.indicator u ∘ Prod.map Y (id : ℝ → ℝ)
    let C := (1+Δ/R)^(2*a)*J
    let S := 2*(r*((D+1)*(4*s)+2)*Real.exp A)
    ContDiff ℝ ∞ V ∧ EqOn (V ∘ Prod.map X (id : ℝ → ℝ)) u O ∧
      tsupport V ⊆ (fun z : Space × ℝ => Y z.1) ⁻¹' K ∧
      ∀ m, let jet (z : Space × ℝ) := orderedWordJet transverseLabelAngleAxis V z m
        MemLp jet p (profileCylinderMeasure a R) ∧
          lpNorm jet p (profileCylinderMeasure a R) ≤ (C^(1/p).toReal*H)*weight m A S := by
  intro V C S
  obtain ⟨hEq,hSmooth,hSupport,hJets⟩ := labelProfile_zeroExtension_iteratedFDeriv_le_weight
    hO hK hBall hKO hRegion u hu hZero hU
  obtain ⟨hV,hVJet⟩ := inverseFlow_comp_profileCylinder_iteratedFDeriv_le_weight hY hX hYX hXY
    ha hR hDisp hDet hA hr (show 0 ≤ 4*s by positivity) hD hH hYJet (O.indicator u) hSmooth hp hJets
  refine ⟨hV,?_,?_,fun m => memLp_and_lpNorm_labelAngle_jet_le_weight hV m (hVJet m)⟩
  · intro z hz
    change O.indicator u (Y (X z.1),z.2) = u z
    rw [hYX z.1]
    exact hEq hz
  · have hClosed : IsClosed ((fun z : Space × ℝ => Y z.1) ⁻¹' K) := hK.preimage (hY.continuous.comp continuous_fst)
    apply closure_minimal _ hClosed
    intro z hz
    have h : Prod.map Y (id : ℝ → ℝ) z ∈ support (O.indicator u) := hz
    exact (hSupport (subset_closure h)).1

end ChaplyginBlowup.Ray
