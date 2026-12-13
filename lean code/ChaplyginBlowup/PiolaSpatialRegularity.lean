import ChaplyginBlowup.SpatialPiolaEquation
import ChaplyginBlowup.PiolaSlabCommutator

/-! Apply finite-order Sobolev regularity to the actual Piola equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

/-- Coefficient derivatives above the requested order are never used. -/
def piolaSpatialOperatorsTo {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    {G D : List Space → SpaceTime → Space →L[ℝ] Space}
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
    (l : List Space) : spaceFirstL2 T →L[ℝ] spaceFirstL2 T :=
  if hl : l.length ≤ n then piolaSpatialCoefficientOperator hT (hG l hl) (hD l hl) else 0

set_option maxHeartbeats 5200000 in
/-- Both coefficient families are the original Piola multipliers at order zero.
Their actual spatial derivatives control the same solution of the projected
equation. No continuity in time of the drift is necessary. -/
theorem exists_piolaJacobiDerivatives {T : ℝ} (hT : 0 < T)
    (U J B : SlabEndomorphism T) (g₀ g₁ : TimeL2 T SpatialL2)
    (n : ℕ) (G D : List Space → SpaceTime → Space →L[ℝ] Space)
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
    (hGram : ActsAsSlabCoefficient (U.adjoint.comp U) (G []))
    (hDrift : ActsAsSlabCoefficient (U.adjoint.comp ((J.adjoint - J + B).comp U)) (D []))
    (mG : ∀ l : List Space, l.length ≤ n → StronglyMeasurable (G l))
    (mD : ∀ l : List Space, l.length ≤ n → StronglyMeasurable (D l))
    (hReg : ∀ l : List Space, l.length < n → ∀ e : Space,
      ∃ CG CD : ℝ≥0,
        (∀ᵐ t ∂timeMeasure T, LipschitzWith CG (fun a : Space => G l (t,a))) ∧
        (∀ᵐ t ∂timeMeasure T, LipschitzWith CD (fun a : Space => D l (t,a))) ∧
        (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
          G (e :: l) (t,a) = fderiv ℝ (fun x : Space => G l (t,x)) a e) ∧
        (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
          D (e :: l) (t,a) = fderiv ℝ (fun x : Space => D l (t,x)) a e))
    {κ : ℝ} (hκ : 0 < κ)
    (hCo : ∀ y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal,
      κ * ‖y‖^2 ≤ ⟪piolaJacobiOperator hT.le U J B y,y⟫)
    {y : TimeL2 T SpatialL2} (hy : y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal)
    (hEq : (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection (piolaJacobiOperator hT.le U J B y) =
      (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection (piolaJacobiSource hT.le U J g₀ g₁))
    (d : List Space → spaceFirstL2 T) (hd : HasSpatialWeakDerivativesTo n d)
    (hd₀ : d [] = slabSpatialSlices T (piolaJacobiSource hT.le U J g₀ g₁)) :
    let A := piolaSpatialOperatorsTo hT.le n hG hD
    let W := slabSpatialPiolaSubspace hT
    ∃ u : List Space → spaceFirstL2 T, u [] = slabSpatialSlices T y ∧
      HasSpatialWeakDerivativesTo n u ∧ ∀ l : List Space, l.length ≤ n →
        let f := d l - spatialWeakCommutator A u l
        u l ∈ W ∧ W.starProjection (A [] (u l)) = W.starProjection f ∧
          κ * ‖u l‖ ≤ ‖W.starProjection f‖ := by
  intro A W
  refine exists_spatialPiolaWeakDerivatives hT (piolaJacobiOperator hT.le U J B) A ?_ n ?_
    hκ hCo hy hEq d hd₀ hd
  · intro x
    have h₀ : ([] : List Space).length ≤ n := Nat.zero_le _
    simp only [A,piolaSpatialOperatorsTo,dif_pos h₀]
    exact slabSpatialSlices_piolaJacobiOperator_eq hT.le U J B (hG [] h₀) (hD [] h₀) hGram hDrift x
  · intro l hl e
    have he : (e :: l).length ≤ n := hl
    obtain ⟨CG,CD,hLG,hLD,hRG,hRD⟩ := hReg l hl e
    obtain ⟨hG',hD',hC,hN,hL⟩ := piolaSpatialCoefficientOperator_commutator hT.le (hG l hl.le)
      (hD l hl.le) (mG l hl.le) (mD l hl.le) (mG (e :: l) he) (mD (e :: l) he)
      hLG hLD e hRG hRD
    refine ⟨_,hC,?_,?_⟩
    · simpa only [A,piolaSpatialOperatorsTo,dif_pos hl.le] using hN
    · simpa only [A,piolaSpatialOperatorsTo,dif_pos hl.le,dif_pos he] using hL

end ChaplyginBlowup.Acoustic
