import ChaplyginBlowup.ProductL2Swap
import ChaplyginBlowup.PiolaSpatialTranslation
import ChaplyginBlowup.TimeSubspaceProjection

/-! Spatial translation commutes with changing the order of the actual Hilbert spaces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

/-- The true space translation applied at almost every time. -/
def slabSpatialTranslate (T : ℝ) (d : Space) : SlabEndomorphism T :=
  (translateSpatialL2 (E := Space) d).toLinearIsometry.toContinuousLinearMap.compLpL 2 (timeMeasure T)

set_option maxHeartbeats 3200000 in
theorem slabSpatialSlices_translate {T : ℝ} (d : Space) (u : TimeL2 T SpatialL2) :
    slabSpatialSlices T (slabSpatialTranslate T d u) = translateSpatialL2 d (slabSpatialSlices T u) := by
  let μ := timeMeasure T
  let ν : Measure Space := volume
  let φ := Prod.map (id : ℝ → ℝ) (d + ·)
  have hφ : MeasurePreserving φ (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (measurePreserving_add_left ν d)
  let f := (slabL2Slices T).symm u
  let g := Lp.compMeasurePreserving φ hφ f
  have hf : slabL2Slices T f = u := (slabL2Slices T).apply_symm_apply _
  have hg : (g : ℝ × Space → Space) =ᵐ[μ.prod ν] f ∘ φ := Lp.coeFn_compMeasurePreserving f hφ
  have hgt : slabL2Slices T g = slabSpatialTranslate T d u := by
    have hu := slabL2Slices_ae f
    rw [hf] at hu
    have hρ := (translateSpatialL2 (E := Space) d).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL
      (μ := timeMeasure T) u
    apply Lp.ext
    filter_upwards [slabL2Slices_ae g,Measure.ae_ae_of_ae_prod hg,hu,hρ] with t h₁ h₂ h₃ h₄
    have h₄' : slabSpatialTranslate T d u t = translateSpatialL2 d (u t) := h₄
    rw [h₄']
    apply Lp.ext
    filter_upwards [h₁,h₂,translateSpatialL2_ae d (u t),
      (measurePreserving_add_left ν d).quasiMeasurePreserving.ae h₃] with x h₁ h₂ h₃ h₄
    change g (t,x) = f (t,d+x) at h₂
    change u t (d+x) = f (t,d+x) at h₄
    exact h₁.trans (h₂.trans (h₄.symm.trans h₃.symm))
  rw [← hgt, ← hf]
  have hgs : ∀ᵐ x ∂ν, ∀ᵐ t ∂μ, g (t,x) = f (t,d+x) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hg)
  apply Lp.ext
  filter_upwards [slabSpatialSlices_ae g,hgs,translateSpatialL2_ae d (slabSpatialSlices T (slabL2Slices T f)),
    (measurePreserving_add_left ν d).quasiMeasurePreserving.ae (slabSpatialSlices_ae f)]
    with x h₁ h₂ h₃ h₄
  rw [h₃]
  apply Lp.ext
  filter_upwards [h₁,h₂,h₄] with t h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

set_option maxHeartbeats 2400000 in
theorem slabSpatialTranslate_pointwisePiola {T : ℝ} (d : Space) (u : TimeL2 T SpatialL2) :
    slabSpatialTranslate T d (pointwiseTimeProjection PiolaSolenoidal T u) =
      pointwiseTimeProjection PiolaSolenoidal T (slabSpatialTranslate T d u) := by
  let A := (translateSpatialL2 (E := Space) d).toLinearIsometry.toContinuousLinearMap
  let B := PiolaSolenoidal.starProjection
  let S := slabSpatialTranslate T d
  let P := pointwiseTimeProjection PiolaSolenoidal T
  have hA (f : TimeL2 T SpatialL2) : (S f : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => A (f t) :=
    A.coeFn_compLpL f
  have hB (f : TimeL2 T SpatialL2) : (P f : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => B (f t) :=
    B.coeFn_compLpL f
  apply Lp.ext
  filter_upwards [hA (P u),hB u,hB (S u),hA u] with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  exact (translateSpatialL2_piolaProjection d (u t)).symm

set_option maxHeartbeats 2800000 in
/-- Translation preserves the combined fixed space and mean-zero projection. -/
theorem slabSpatialTranslate_meanZeroPiola {T : ℝ} (hT : 0 < T) (d : Space) (u : TimeL2 T SpatialL2) :
    slabSpatialTranslate T d ((meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection u) =
      (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection (slabSpatialTranslate T d u) := by
  rw [meanZeroTimeSubspace_projection hT PiolaSolenoidal,comp_apply,comp_apply]
  rw [show slabSpatialTranslate T d (timeMeanZeroProjection hT.le (pointwiseTimeProjection PiolaSolenoidal T u)) =
    timeMeanZeroProjection hT.le (slabSpatialTranslate T d (pointwiseTimeProjection PiolaSolenoidal T u)) from
      (meanZero_compLpL_commutes hT.le
        (translateSpatialL2 (E := Space) d).toLinearIsometry.toContinuousLinearMap _).symm]
  rw [slabSpatialTranslate_pointwisePiola]

end ChaplyginBlowup.TimeSobolev
