import ChaplyginBlowup.PiolaSlabCoefficients
import ChaplyginBlowup.SpatialWeakOperatorProduct
import ChaplyginBlowup.SpatialWeakTranslationOperator

/-! In the fixed spatial derivative problem the two original sources
are multipliers and a backward time integral on the same spatial slices. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

theorem slabSpatialSlices_coefficient {T : ℝ}
    {C : SpaceTime → Space →L[ℝ] Space} (hC : MemLp C ∞ (labelSlabMeasure T))
    (M : SlabEndomorphism T) (hM : ActsAsSlabCoefficient M C)
    (u : TimeL2 T SpatialL2) :
    slabSpatialSlices T (M u) = spaceFirstSlabMultiplier hC (slabSpatialSlices T u) := by
  let S := slabSpatialSlices T
  let e := slabL2Slices T
  let f := e.symm u
  have hf : e f = u := e.apply_symm_apply _
  rw [← hf]
  change S (M (e f)) = spaceFirstSlabMultiplier hC (spaceFirstSlabEquiv T f)
  rw [spaceFirstSlabMultiplier_apply]
  exact congrArg S (slabL2Slices_boundedL2Multiplier hC M hM f).symm

set_option maxHeartbeats 14000000 in
theorem slabSpatialSlices_piolaJacobiSource {T : ℝ} (hT : 0 ≤ T)
    (U A : SlabEndomorphism T) {C D : SpaceTime → Space →L[ℝ] Space}
    (hC : MemLp C ∞ (labelSlabMeasure T)) (hD : MemLp D ∞ (labelSlabMeasure T))
    (hU : ActsAsSlabCoefficient U.adjoint C)
    (hDrep : ActsAsSlabCoefficient (U.adjoint.comp A.adjoint) D)
    (G₀ G₁ : TimeL2 T SpatialL2) :
    let S := slabSpatialSlices T
    let I := (timeBackwardIntegral (E := Space) hT).compLpL 2 (volume : Measure Space)
    S (piolaJacobiSource hT U A G₀ G₁) =
      spaceFirstSlabMultiplier hC (S G₁) +
        I (spaceFirstSlabMultiplier hD (S G₁) - spaceFirstSlabMultiplier hC (S G₀)) := by
  intro S I
  let u₁ : TimeL2 T SpatialL2 := U.adjoint G₁
  let u₀ : TimeL2 T SpatialL2 := U.adjoint G₀
  let w₁ : TimeL2 T SpatialL2 := (U.adjoint.comp A.adjoint) G₁
  let B := timeBackwardIntegral (E := SpatialL2) hT
  have hU₁ : S u₁ = spaceFirstSlabMultiplier hC (S G₁) :=
    slabSpatialSlices_coefficient hC U.adjoint hU G₁
  have hU₀ : S u₀ = spaceFirstSlabMultiplier hC (S G₀) :=
    slabSpatialSlices_coefficient hC U.adjoint hU G₀
  have hW : S w₁ = spaceFirstSlabMultiplier hD (S G₁) :=
    slabSpatialSlices_coefficient hD (U.adjoint.comp A.adjoint) hDrep G₁
  have hR : U.adjoint (A.adjoint G₁-G₀) = w₁-u₀ :=
    map_sub U.adjoint (A.adjoint G₁) G₀
  have hSrc : piolaJacobiSource hT U A G₀ G₁ = u₁+B (w₁-u₀) :=
    congrArg (fun r : TimeL2 T SpatialL2 => u₁+B r) hR
  have hInt : S (B (w₁-u₀)) = I (S (w₁-u₀)) :=
    slabSpatialSlices_timeBackwardIntegral hT (w₁-u₀)
  have hSub : S (w₁-u₀) = S w₁-S u₀ := map_sub S w₁ u₀
  calc
    S (piolaJacobiSource hT U A G₀ G₁) = S (u₁+B (w₁-u₀)) := congrArg S hSrc
    _ = S u₁+S (B (w₁-u₀)) := map_add S u₁ (B (w₁-u₀))
    _ = S u₁+I (S (w₁-u₀)) := congrArg (fun r : spaceFirstL2 T => S u₁+r) hInt
    _ = S u₁+I (S w₁-S u₀) := congrArg (fun r : spaceFirstL2 T => S u₁+I r) hSub
    _ = _ := congrArg₂ (fun r s : spaceFirstL2 T => r+I s) hU₁ (congrArg₂ Sub.sub hW hU₀)

set_option maxHeartbeats 6800000 in
/-- The actual source differentiated by the ordered weak product rule. -/
theorem hasSpatialWeakDerivativesTo_piolaJacobiSource {T : ℝ} (hT : 0 ≤ T)
    (U A : SlabEndomorphism T) {C D : SpaceTime → Space →L[ℝ] Space}
    (hC : MemLp C ∞ (labelSlabMeasure T)) (hD : MemLp D ∞ (labelSlabMeasure T))
    (hU : ActsAsSlabCoefficient U.adjoint C)
    (hDrep : ActsAsSlabCoefficient (U.adjoint.comp A.adjoint) D)
    (G₀ G₁ : TimeL2 T SpatialL2) (n : ℕ)
    (C₀ D₀ : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
    (hC₀ : C₀ [] = spaceFirstSlabMultiplier hC) (hD₀ : D₀ [] = spaceFirstSlabMultiplier hD)
    (hLim : ∀ P ∈ ({C₀,D₀} : Set (List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)),
      ∀ (l : List Space), l.length < n → ∀ (e : Space) (x : spaceFirstL2 T),
        Tendsto (fun k => spatialDifferenceCommutator e (differenceStep k) (P l) x)
          atTop (𝓝 (P (e::l) x)))
    (g₀ g₁ : List Space → spaceFirstL2 T) (hg₀ : HasSpatialWeakDerivativesTo n g₀)
    (hg₁ : HasSpatialWeakDerivativesTo n g₁)
    (hG₀ : g₀ [] = slabSpatialSlices T G₀) (hG₁ : g₁ [] = slabSpatialSlices T G₁) :
    let I := (timeBackwardIntegral (E := Space) hT).compLpL 2 (volume : Measure Space)
    let prod (B : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
      (g : List Space → spaceFirstL2 T) (l : List Space) :=
        B [] (g l) + spatialWeakCommutator B g l
    let d (l : List Space) := prod C₀ g₁ l + I (prod D₀ g₁ l - prod C₀ g₀ l)
    d [] = slabSpatialSlices T (piolaJacobiSource hT U A G₀ G₁) ∧
      HasSpatialWeakDerivativesTo n d := by
  intro I prod d
  have hprod (B : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)
      (hB : B ∈ ({C₀,D₀} : Set (List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T)))
      (g : List Space → spaceFirstL2 T) (hg : HasSpatialWeakDerivativesTo n g) :
      HasSpatialWeakDerivativesTo n (prod B g) := by
    exact hg.operatorProduct B (hLim B hB)
  refine ⟨?_,?_⟩
  · simp only [d,prod,spatialWeakCommutator_nil,add_zero,hC₀,hD₀,hG₀,hG₁]
    exact (slabSpatialSlices_piolaJacobiSource hT U A hC hD hU hDrep G₀ G₁).symm
  · intro l e hl
    have hCg₀ := hprod C₀ (by simp) g₀ hg₀ l e hl
    have hCg₁ := hprod C₀ (by simp) g₁ hg₁ l e hl
    have hDg₁ := hprod D₀ (by simp) g₁ hg₁ l e hl
    exact hCg₁.add ((hDg₁.sub hCg₀).compLpL (timeBackwardIntegral (E := Space) hT))

end ChaplyginBlowup.Acoustic
