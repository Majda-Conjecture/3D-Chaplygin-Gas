import ChaplyginBlowup.LagrangianMovingProjection
import ChaplyginBlowup.LagrangianWeakPiola
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! The fixed divergence projection commutes with genuine spatial translations. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Helmholtz

/-- Spatial translation as a unitary map on genuine unweighted (L²). -/
def translateSpatialL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : Space) :
    Lp E 2 (volume : Measure Space) ≃ₗᵢ[ℝ] Lp E 2 (volume : Measure Space) := by
  let μ : Measure Space := volume
  let U := Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) ℝ (d + ·) (measurePreserving_add_left μ d)
  refine LinearIsometryEquiv.ofSurjective U ?_
  intro f
  let V := Lp.compMeasurePreserving (-d + ·) (measurePreserving_add_left μ (-d)) f
  refine ⟨V,Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving V (measurePreserving_add_left μ d),
    (measurePreserving_add_left μ d).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_left μ (-d)))] with a ha hv
  change U V a = f a
  change U V a = V (d + a) at ha
  change V (d + a) = f (-d + (d + a)) at hv
  rw [ha,hv,neg_add_cancel_left]

theorem translateSpatialL2_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Space) (f : Lp E 2 (volume : Measure Space)) :
    (translateSpatialL2 d f : Space → E) =ᵐ[volume] fun a => f (d + a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_left volume d)

theorem translateSpatialL2_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Space) (f : Lp E 2 (volume : Measure Space)) :
    (translateSpatialL2 d).symm f = translateSpatialL2 (-d) f := by
  apply (translateSpatialL2 d).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [translateSpatialL2_ae d (translateSpatialL2 (-d) f),
    (measurePreserving_add_left volume d).quasiMeasurePreserving.ae
      (translateSpatialL2_ae (-d) f)] with a ha hv
  rw [ha,hv,neg_add_cancel_left]

private def translateScalarTest (d : Space) (φ : ScalarTest) : ScalarTest :=
  pullbackScalarTest (Homeomorph.addLeft d) (contDiff_const.add contDiff_id) φ

private theorem gradient_translateScalarTest (d : Space) (φ : ScalarTest) (a : Space) :
    gradient (translateScalarTest d φ) a = gradient φ (d + a) := by
  unfold gradient
  have hτ : HasFDerivAt (d + ·) (ContinuousLinearMap.id ℝ Space) a := by
    simpa only [id_eq] using (hasFDerivAt_id (𝕜 := ℝ) a).const_add d
  have hφ : DifferentiableAt ℝ (φ : Space → ℝ) (d + a) :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  change (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ ((φ : Space → ℝ) ∘ (d + ·)) a) = _
  rw [fderiv_comp a hφ hτ.differentiableAt, hτ.fderiv, comp_id]

theorem translateSpatialL2_mem_piolaSolenoidal {u : SpatialL2} (hu : u ∈ PiolaSolenoidal) (d : Space) :
    translateSpatialL2 d u ∈ PiolaSolenoidal := by
  rw [mem_piolaSolenoidal_iff] at hu ⊢
  intro φ
  let ψ := translateScalarTest (-d) φ
  calc
    _ = ∫ a, ⟪u (d + a), gradient φ a⟫ :=
      integral_congr_ae ((translateSpatialL2_ae d u).mono fun a h => congrArg
        (fun y : Space => ⟪y,gradient φ a⟫) h)
    _ = ∫ a, ⟪u (d + a), gradient ψ (d + a)⟫ := by
      congr 1
      funext a
      rw [show ψ = translateScalarTest (-d) φ from rfl, gradient_translateScalarTest, neg_add_cancel_left]
    _ = ∫ a, ⟪u a,gradient ψ a⟫ :=
      (measurePreserving_add_left (volume : Measure Space) d).integral_comp
        (Homeomorph.addLeft d).measurableEmbedding (fun y : Space => ⟪u y,gradient ψ y⟫)
    _ = 0 := hu ψ

/-- The projection onto the fixed Piola constraint commutes with each
finite translation, including both directions of a difference quotient. -/
theorem translateSpatialL2_piolaProjection (d : Space) (u : SpatialL2) :
    PiolaSolenoidal.starProjection (translateSpatialL2 d u) =
      translateSpatialL2 d (PiolaSolenoidal.starProjection u) := by
  let W := PiolaSolenoidal
  let L := translateSpatialL2 (E := Space) d
  let p := W.starProjection u
  change W.starProjection (L u) = L p
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (translateSpatialL2_mem_piolaSolenoidal (W.starProjection_apply_mem u) d)
  intro w hw
  have hInv : L.symm w ∈ W := by
    rw [show L.symm w = translateSpatialL2 (-d) w from translateSpatialL2_inverse d w]
    exact translateSpatialL2_mem_piolaSolenoidal hw (-d)
  have hOrth := W.starProjection_inner_eq_zero u (L.symm w) hInv
  calc
    _ = ⟪L (u - p),L (L.symm w)⟫ := by rw [map_sub, L.apply_symm_apply]
    _ = ⟪u - p,L.symm w⟫ := L.inner_map_map _ _
    _ = 0 := hOrth

end ChaplyginBlowup.Acoustic
