import ChaplyginBlowup.AcousticEnergyCurve
import ChaplyginBlowup.SpatialTranslationComposition

/-! The genuine curl-free component of the scalar/vector acoustic energy space. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Helmholtz TimeSobolev

def acousticVectorL2 : EnergySpace →L[ℝ] SpatialL2 :=
  (WithLp.sndL 2 ℝ ℝ Space).compLpL 2 (volume : Measure Space)

def acousticScalarL2 : EnergySpace →L[ℝ] Lp ℝ 2 (volume : Measure Space) :=
  (WithLp.fstL 2 ℝ ℝ Space).compLpL 2 (volume : Measure Space)

/-- Only the vector component has a constraint. It belongs to the actual
closure of compact smooth gradients. -/
def AcousticGradientConstraint : Submodule ℝ EnergySpace :=
  (PiolaSolenoidal.starProjection.comp acousticVectorL2).ker

instance : CompleteSpace AcousticGradientConstraint := by
  unfold AcousticGradientConstraint
  exact ((PiolaSolenoidal.starProjection.comp acousticVectorL2).isClosed_ker).completeSpace_coe

theorem mem_acousticGradientConstraint_iff (u : EnergySpace) :
    u ∈ AcousticGradientConstraint ↔ acousticVectorL2 u ∈ gradientSpace (volume : Measure Space) := by
  change PiolaSolenoidal.starProjection (acousticVectorL2 u) = 0 ↔
    acousticVectorL2 u ∈ gradientSpace (volume : Measure Space)
  rw [show PiolaSolenoidal.starProjection (acousticVectorL2 u) =
      acousticVectorL2 u - (gradientSpace (volume : Measure Space)).starProjection (acousticVectorL2 u) from
      (gradientSpace (volume : Measure Space)).starProjection_orthogonal_val _,
    sub_eq_zero,eq_comm,Submodule.starProjection_eq_self_iff]

theorem acousticGradientConstraint_translate {u : EnergySpace}
    (hu : u ∈ AcousticGradientConstraint) (d : Space) :
    translateSpatialL2 d u ∈ AcousticGradientConstraint := by
  change PiolaSolenoidal.starProjection (acousticVectorL2 u) = 0 at hu
  change PiolaSolenoidal.starProjection (acousticVectorL2 (translateSpatialL2 d u)) = 0
  have he := spatialTranslate_compLpL_eq (WithLp.sndL 2 ℝ ℝ Space) d u
  rw [show acousticVectorL2 (translateSpatialL2 d u) = translateSpatialL2 d (acousticVectorL2 u) from he.symm,
    translateSpatialL2_piolaProjection,hu,map_zero]

set_option maxHeartbeats 1800000 in
/-- The projection used in the acoustic regularisation commutes with every
spatial translation at fixed time. -/
theorem acousticGradientProjection_translate (d : Space) (u : EnergySpace) :
    AcousticGradientConstraint.starProjection (translateSpatialL2 d u) =
      translateSpatialL2 d (AcousticGradientConstraint.starProjection u) := by
  let W := AcousticGradientConstraint
  let L := translateSpatialL2 (E := WithLp 2 (ℝ × Space)) d
  let p := W.starProjection u
  change W.starProjection (L u) = L p
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (acousticGradientConstraint_translate (W.starProjection_apply_mem u) d)
  intro w hw
  have hInv : L.symm w ∈ W := by
    rw [show L.symm w = translateSpatialL2 (-d) w from translateSpatialL2_inverse d w]
    exact acousticGradientConstraint_translate hw (-d)
  calc
    _ = ⟪L (u - p),L (L.symm w)⟫ := by rw [map_sub,L.apply_symm_apply]
    _ = ⟪u - p,L.symm w⟫ := L.inner_map_map _ _
    _ = 0 := W.starProjection_inner_eq_zero u (L.symm w) hInv

end ChaplyginBlowup.Acoustic
