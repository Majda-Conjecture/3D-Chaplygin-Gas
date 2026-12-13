import ChaplyginBlowup.ProfileEulerianFiniteTimeWeights
import ChaplyginBlowup.ProfileSupportedFrameTimeWeights

/-! Full physical mixed bound for the supported amplitude obtained
from the very same frame product and original flow. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open Acoustic (SpaceTime)
open DerivativeWeight

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxHeartbeats 22500000 in
theorem exists_profile_physicalFrameTimeJets_le_weight : ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {T ℓ w R Δ J a r s D C CQ HW θ : ℝ} (hT : 0 < T) (X Y v : SpaceTime → Space)
      {O : Set (Space × ℝ)} {K : Set Space} (_hO : IsOpen O) (_hK : IsClosed K)
      (_hBall : K ⊆ Metric.closedBall 0 (ℓ/2)) (_hKO : K ×ˢ (univ : Set ℝ) ⊆ O)
      (_hRegion : transverseLabelAngleRegion ℓ ⊆ O)
      (Q : ℝ × (Space × ℝ) → E →L[ℝ] V) (W : ℝ × (Space × ℝ) → E),
      0 ≤ w → 0 < R → 0 ≤ a → 1 ≤ r → 1 ≤ s → 0 ≤ D → 0 ≤ C → 0 ≤ CQ → 0 ≤ HW →
      0 < θ → θ ≤ 1 → ∀ {p : ℝ≥0∞}, 1 ≤ p →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      ContDiffOn ℝ ∞ Q (I ×ˢ O) → ContDiffOn ℝ ∞ W (I ×ˢ O) →
      ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
      (∀ (t : I) y, HasDerivWithinAt (fun q => X (q,y)) (v (t,X (t,y))) I (t:ℝ)) →
      (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
      (∀ (t : I) (z : Space × ℝ), z ∈ O → z.1 ∉ K → Q (t,z) (W (t,z)) = 0) →
      ∀ (t : I) (N : ℕ) (q : ℝ),
      (∀ y, ‖X (t,y)-y‖ ≤ Δ) → (∀ y, |(fderiv ℝ (fun x => X (t,x)) y).det| ≤ J) →
      (∀ n > 0, ∀ x, ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ D*weight n a r) →
      let A (z : ℝ × (Space × ℝ)) : Space × ℝ :=
        ((fderiv ℝ (fun x => Y (z.1,x)) (X (z.1,z.2.1))) (v (z.1,X (z.1,z.2.1))),0)
      let aJet (k : ℕ) (x : Space × ℝ) := iteratedDerivWithin k (fun r => A (r,x)) I t
      let qJet (k : ℕ) (x : Space × ℝ) := iteratedDerivWithin k (fun r => Q (r,x)) I t
      let wJet (k : ℕ) (x : Space × ℝ) := iteratedDerivWithin k (fun r => W (r,x)) I t
      (∀ k < N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet transverseLabelAngleAxis (aJet k) (x:Space × ℝ) m‖ ≤ C*weight m a s) →
      (∀ k ≤ N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet transverseLabelAngleAxis (qJet k) (x:Space × ℝ) m‖ ≤ CQ*weight m a s) →
      (∀ k ≤ N, ∀ m, let jet (x : transverseLabelAngleRegion ℓ) :=
        q • orderedWordJet transverseLabelAngleAxis (wJet k) (x:Space × ℝ) m
        MemLp jet p (transverseWeightedLabelAngleMeasure ℓ w R) ∧
          lpNorm jet p (transverseWeightedLabelAngleMeasure ℓ w R) ≤ HW*weight m a s) →
      let aJ : ℕ → ℝ := Nat.rec a (fun _ b => b+θ*(1+b))
      let rJ : ℕ → ℝ := Nat.rec s (fun _ r => 8*r)
      let L (j : ℕ) := 4*rJ j*Real.exp (Cshift*(1+aJ j)*2^16*(θ⁻¹)^15)
      let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*CQ*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*C*L j)))
      let u := ((univ : Set ℝ) ×ˢ O).indicator (fun z : ℝ × (Space × ℝ) => Q z (W z))
      let U (z : ℝ × (Space × ℝ)) := u (z.1,(Y (z.1,z.2.1),z.2.2))
      let Uj (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun v => U (v,x)) I t
      ∀ j ≤ N, ∀ m, let jet (x : Space × ℝ) := q • orderedWordJet transverseLabelAngleAxis (Uj j) x m
      MemLp jet p (profileCylinderMeasure w R) ∧
        lpNorm jet p (profileCylinderMeasure w R) ≤ (((1+Δ/R)^(2*w)*J)^(1/p).toReal*HJ j)*
          weight m (aJ j) (2*(r*((D+1)*(4*rJ j)+2)*Real.exp (aJ j))) := by
  obtain ⟨Cshift,hPos,phys⟩ := exists_profile_eulerianFiniteTimeJets_le_weight (E := V)
  refine ⟨Cshift,hPos,?_⟩
  intro T ℓ w R Δ J a r s D C CQ HW θ hT X Y v O K hO hK hBall hKO hRegion Q W hw hR ha hr hs hD hC hCQ hHW
    hθ hθ₁ p hp I S hQ hW hX hY hv hPath hYX hXY hZero t N q hDisp hDet hYJets A aJet qJet wJet hA hQJ hWJ
    aJ rJ L HJ u U Uj
  obtain ⟨hU,hUSupp,hUJ⟩ := profile_supported_frameTimeJets_le_weight (a := w) (R := R) hT hO hK hKO hRegion
    Q W N t q ha (zero_le_one.trans hs) hCQ hHW hp hQ hW hZero hQJ hWJ
  exact phys hT X Y v u hK hw hR hBall ha hr hs hD hC (by positivity) hθ hθ₁ hp
    hU hX hY hv hPath hYX hXY hUSupp t N q hDisp hDet hYJets hA hUJ

end ChaplyginBlowup.Ray
