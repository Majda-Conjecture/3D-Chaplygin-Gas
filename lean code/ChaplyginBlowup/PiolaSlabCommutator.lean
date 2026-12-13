import ChaplyginBlowup.PiolaSlabCoefficients
import ChaplyginBlowup.SpatialCommutatorCalculus
import ChaplyginBlowup.SpatialTranslationComposition
import ChaplyginBlowup.SlabLipschitzCoefficientDifference

/-! The backward integral and both actual Piola matrix fields in the spatial commutator. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal NNReal

namespace ChaplyginBlowup.TimeSobolev

open Acoustic Variational

variable {T : ℝ}

private theorem spatialDifferenceCommutator_compLpL_eq_zero (M : TimeL2 T Space →L[ℝ] TimeL2 T Space)
    (e : Space) (h : ℝ) (u : spaceFirstL2 T) :
    spatialDifferenceCommutator e h (M.compLpL 2 (volume : Measure Space)) u = 0 := by
  simp only [spatialDifferenceCommutator,spatialDifference,spatialTranslate_compLpL_eq,map_smul,map_sub,sub_self]

def piolaSpatialCoefficientOperator (hT : 0 ≤ T) {G D : SpaceTime → Space →L[ℝ] Space}
    (hG : MemLp G ∞ (labelSlabMeasure T)) (hD : MemLp D ∞ (labelSlabMeasure T)) :
    spaceFirstL2 T →L[ℝ] spaceFirstL2 T :=
  spaceFirstSlabMultiplier hG + ((timeBackwardIntegral (E := Space) hT).compLpL 2
    (volume : Measure Space)).comp (spaceFirstSlabMultiplier hD)

theorem slabSpatialSlices_piolaJacobiOperator_eq (hT : 0 ≤ T)
    (U J B : SlabEndomorphism T) {G D : SpaceTime → Space →L[ℝ] Space}
    (hG : MemLp G ∞ (labelSlabMeasure T)) (hD : MemLp D ∞ (labelSlabMeasure T))
    (h₀ : ActsAsSlabCoefficient (U.adjoint.comp U) G)
    (h₁ : ActsAsSlabCoefficient (U.adjoint.comp ((J.adjoint-J+B).comp U)) D)
    (u : TimeL2 T SpatialL2) :
    piolaSpatialCoefficientOperator hT hG hD (slabSpatialSlices T u) =
      slabSpatialSlices T (piolaJacobiOperator hT U J B u) :=
  (slabSpatialSlices_piolaJacobiOperator hT U J B hG hD h₀ h₁ u).symm

set_option maxHeartbeats 2300000 in
/-- The exact differentiated operator has the same backward time integral.
The coefficient regularity here is spatial Lipschitz with measurable time. -/
theorem piolaSpatialCoefficientOperator_commutator (hT : 0 ≤ T)
    {G D G' D' : SpaceTime → Space →L[ℝ] Space}
    (hG : MemLp G ∞ (labelSlabMeasure T)) (hD : MemLp D ∞ (labelSlabMeasure T))
    (mG : StronglyMeasurable G) (mD : StronglyMeasurable D)
    (mG' : StronglyMeasurable G') (mD' : StronglyMeasurable D')
    {CG CD : ℝ≥0} (hLG : ∀ᵐ t ∂timeMeasure T, LipschitzWith CG (fun a : Space => G (t,a)))
    (hLD : ∀ᵐ t ∂timeMeasure T, LipschitzWith CD (fun a : Space => D (t,a))) (e : Space)
    (hRG : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      G' (t,a) = fderiv ℝ (fun x : Space => G (t,x)) a e)
    (hRD : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      D' (t,a) = fderiv ℝ (fun x : Space => D (t,x)) a e) :
    let I := (timeBackwardIntegral (E := Space) hT).compLpL 2 (volume : Measure Space)
    let C := (CG : ℝ) * ‖e‖ + ‖I‖ * ((CD : ℝ) * ‖e‖)
    ∃ (hG' : MemLp G' ∞ (labelSlabMeasure T)) (hD' : MemLp D' ∞ (labelSlabMeasure T)),
      0 ≤ C ∧ (∀ h ∈ Ioc (0 : ℝ) 1, ∀ u : spaceFirstL2 T,
        ‖spatialDifferenceCommutator e h (piolaSpatialCoefficientOperator hT hG hD) u‖ ≤ C * ‖u‖) ∧
      ∀ u : spaceFirstL2 T, Tendsto
        (fun n => spatialDifferenceCommutator e (differenceStep n) (piolaSpatialCoefficientOperator hT hG hD) u)
          atTop (𝓝 (piolaSpatialCoefficientOperator hT hG' hD' u)) := by
  intro I C
  obtain ⟨hG',hCG⟩ := slabLipschitzCoefficient_commutator_bounds hG mG mG' hLG e hRG
  obtain ⟨hD',hCD⟩ := slabLipschitzCoefficient_commutator_bounds hD mD mD' hLD e hRD
  have hComm (h : ℝ) (u : spaceFirstL2 T) :
      spatialDifferenceCommutator e h (piolaSpatialCoefficientOperator hT hG hD) u =
      spatialDifferenceCommutator e h (spaceFirstSlabMultiplier hG) u +
        I (spatialDifferenceCommutator e h (spaceFirstSlabMultiplier hD) u) := by
    rw [piolaSpatialCoefficientOperator,spatialDifferenceCommutator_add,
      spatialDifferenceCommutator_comp,spatialDifferenceCommutator_compLpL_eq_zero,zero_add]
  refine ⟨hG',hD',by dsimp only [C]; positivity,?_,?_⟩
  · intro h hh u
    rw [hComm]
    calc
      _ ≤ ‖spatialDifferenceCommutator e h (spaceFirstSlabMultiplier hG) u‖ +
          ‖I (spatialDifferenceCommutator e h (spaceFirstSlabMultiplier hD) u)‖ := norm_add_le ..
      _ ≤ ((CG : ℝ) * ‖e‖) * ‖u‖ + (‖I‖ * (((CD : ℝ) * ‖e‖) * ‖u‖)) :=
        add_le_add ((hCG u).1 h hh) ((I.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hCD u).1 h hh) (norm_nonneg I)))
      _ = C * ‖u‖ := by dsimp only [C]; ring
  · intro u
    have hV := (hCG u).2.add ((I.continuous.tendsto _).comp (hCD u).2)
    exact hV.congr' (Eventually.of_forall fun n => (hComm (differenceStep n) u).symm)

end ChaplyginBlowup.TimeSobolev
