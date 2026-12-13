import ChaplyginBlowup.SlabSpatialTranslation

/-! The actual mean-zero solenoidal subspace in spatial-first coordinates. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

/-- Transport both original constraints through the exact change of (L^2) order. -/
def slabSpatialPiolaSubspace {T : ℝ} (hT : 0 < T) :
    Submodule ℝ (HilbertSpatialL2 (TimeL2 T Space)) :=
  ((1 - (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection).comp
    (slabSpatialSlices T).symm.toLinearIsometry.toContinuousLinearMap).ker

instance {T : ℝ} (hT : 0 < T) : CompleteSpace (slabSpatialPiolaSubspace hT) :=
  (ContinuousLinearMap.isClosed_ker _).completeSpace_coe

set_option maxHeartbeats 1800000 in
theorem mem_slabSpatialPiolaSubspace {T : ℝ} (hT : 0 < T)
    (u : HilbertSpatialL2 (TimeL2 T Space)) :
    u ∈ slabSpatialPiolaSubspace hT ↔ (slabSpatialSlices T).symm u ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal := by
  change (slabSpatialSlices T).symm u -
    (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection ((slabSpatialSlices T).symm u) = 0 ↔ _
  rw [sub_eq_zero,eq_comm,Submodule.starProjection_eq_self_iff]

set_option maxHeartbeats 2100000 in
theorem slabSpatialPiolaSubspace_starProjection {T : ℝ} (hT : 0 < T) (u : TimeL2 T SpatialL2) :
    slabSpatialSlices T ((meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection u) =
      (slabSpatialPiolaSubspace hT).starProjection (slabSpatialSlices T u) := by
  let S := slabSpatialPiolaSubspace hT
  let W := meanZeroTimeSubspace hT.le PiolaSolenoidal
  let e := slabSpatialSlices T
  let r := W.starProjection u
  have hr : e r ∈ S := by
    apply (mem_slabSpatialPiolaSubspace hT (e r)).mpr
    rw [e.symm_apply_apply]
    exact W.starProjection_apply_mem u
  change e r = S.starProjection (e u)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hr
  intro v hv
  have hW : e.symm v ∈ W := (mem_slabSpatialPiolaSubspace hT v).mp hv
  calc
    _ = ⟪e (u - r),e (e.symm v)⟫ := by rw [map_sub,e.apply_symm_apply]
    _ = ⟪u - r,e.symm v⟫ := e.inner_map_map _ _
    _ = 0 := W.starProjection_inner_eq_zero u _ hW

set_option maxHeartbeats 2600000 in
theorem slabSpatialPiola_projection_translate {T : ℝ} (hT : 0 < T) (d : Space)
    (u : HilbertSpatialL2 (TimeL2 T Space)) :
    (slabSpatialPiolaSubspace hT).starProjection (translateSpatialL2 d u) =
      translateSpatialL2 d ((slabSpatialPiolaSubspace hT).starProjection u) := by
  obtain ⟨v,rfl⟩ := (slabSpatialSlices T).surjective u
  let P := (slabSpatialPiolaSubspace hT).starProjection
  let Q := (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection
  let e := slabSpatialSlices T
  let τ := slabSpatialTranslate T d
  calc
    _ = P (e (τ v)) := congrArg P (slabSpatialSlices_translate d v).symm
    _ = e (Q (τ v)) := (slabSpatialPiolaSubspace_starProjection hT (τ v)).symm
    _ = e (τ (Q v)) := congrArg e (slabSpatialTranslate_meanZeroPiola hT d v).symm
    _ = translateSpatialL2 d (e (Q v)) := slabSpatialSlices_translate d (Q v)
    _ = _ := congrArg (translateSpatialL2 d) (slabSpatialPiolaSubspace_starProjection hT v)

end ChaplyginBlowup.TimeSobolev
