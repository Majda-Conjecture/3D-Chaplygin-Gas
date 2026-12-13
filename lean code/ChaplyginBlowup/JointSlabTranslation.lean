import ChaplyginBlowup.SlabSpatialTranslation
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! The same genuine spatial translation on the joint and both sliced spaces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

/-- Translations of the label at fixed time on the actual product measure. -/
def translateLabel (d : Space) : ℝ × Space → ℝ × Space := Prod.map id (d + ·)

theorem measurePreserving_translateLabel (T : ℝ) (d : Space) :
    MeasurePreserving (translateLabel d) ((timeMeasure T).prod (volume : Measure Space))
      ((timeMeasure T).prod (volume : Measure Space)) :=
  (MeasurePreserving.id (timeMeasure T)).prod (measurePreserving_add_left (volume : Measure Space) d)

def jointSlabSpatialTranslate {T : ℝ} (d : Space) (u : SlabFields T) : SlabFields T :=
  Lp.compMeasurePreserving (translateLabel d) (measurePreserving_translateLabel T d) u

theorem jointSlabSpatialTranslate_ae {T : ℝ} (d : Space) (u : SlabFields T) :
    (jointSlabSpatialTranslate d u : ℝ × Space → Space) =ᵐ[(timeMeasure T).prod volume]
      fun z => u (z.1,d + z.2) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_translateLabel T d)

set_option maxHeartbeats 2300000 in
theorem slabL2Slices_jointSlabSpatialTranslate {T : ℝ} (d : Space) (f : SlabFields T) :
    slabL2Slices T (jointSlabSpatialTranslate d f) = slabSpatialTranslate T d (slabL2Slices T f) := by
  let g := jointSlabSpatialTranslate d f
  let u := slabL2Slices T f
  let L := (translateSpatialL2 (E := Space) d).toLinearIsometry.toContinuousLinearMap
  have hρ : (slabSpatialTranslate T d u : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => L (u t) :=
    L.coeFn_compLpL u
  apply Lp.ext
  filter_upwards [slabL2Slices_ae g,Measure.ae_ae_of_ae_prod (jointSlabSpatialTranslate_ae d f),
    slabL2Slices_ae f,hρ] with t h₁ h₂ h₃ h₄
  have h₄' : slabSpatialTranslate T d u t = translateSpatialL2 d (u t) := h₄
  rw [h₄']
  apply Lp.ext
  filter_upwards [h₁,h₂,translateSpatialL2_ae d (u t),
    (measurePreserving_add_left (volume : Measure Space) d).quasiMeasurePreserving.ae h₃]
    with x h₁ h₂ h₃ h₄
  change g (t,x) = f (t,d+x) at h₂
  change u t (d+x) = f (t,d+x) at h₄
  exact h₁.trans (h₂.trans (h₄.symm.trans h₃.symm))

set_option maxHeartbeats 1400000 in
theorem spaceFirstSlabSlices_jointSlabSpatialTranslate {T : ℝ} (d : Space) (f : SlabFields T) :
    slabSpatialSlices T (slabL2Slices T (jointSlabSpatialTranslate d f)) =
      translateSpatialL2 d (slabSpatialSlices T (slabL2Slices T f)) := by
  exact (congrArg (slabSpatialSlices T) (slabL2Slices_jointSlabSpatialTranslate d f)).trans
    (slabSpatialSlices_translate d (slabL2Slices T f))

/-- Strong continuity of spatial translations also holds on joint (L²). -/
theorem continuous_jointSlabSpatialTranslate {T : ℝ} (u : SlabFields T) :
    Continuous (fun d => jointSlabSpatialTranslate d u) := by
  let F (d : Space) : C(ℝ × Space, ℝ × Space) :=
    ⟨translateLabel d,continuous_fst.prodMk (continuous_const.add continuous_snd)⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F
    (show Continuous (fun q : Space × (ℝ × Space) => (q.2.1,q.1 + q.2.2)) from
      (continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.add (continuous_snd.comp continuous_snd)))
  exact continuous_const.compMeasurePreservingLp hF (measurePreserving_translateLabel T) ENNReal.ofNat_ne_top

end ChaplyginBlowup.TimeSobolev
