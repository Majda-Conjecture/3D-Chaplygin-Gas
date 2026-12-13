import ChaplyginBlowup.JacobiFixedProjection
import ChaplyginBlowup.TimeSubspaceProjection
import ChaplyginBlowup.PiolaSpatialTranslation
import ChaplyginBlowup.Variational

/-! The fixed projected-operator construction follows the organization
of Alpöge–Buckmaster–Coiculescu, TorusEuler/ProjectedHilbertInverse.lean
and EndpointL2Inverse.lean, commit fd3a1588967810b9abe42a1dcf46ee662d6434e2.
The variational form and its operators are the Chaplygin ones. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Variational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 4200000 in
theorem exists_coercive_projectedInverse (W : Submodule ℝ H) [CompleteSpace W]
    (A : H →L[ℝ] H) {κ : ℝ} (hκ : 0 < κ)
    (hA : ∀ u : W, κ*‖u‖^2 ≤ ⟪A (u : H),(u : H)⟫) :
    ∃ R : H →L[ℝ] W, ‖R‖ ≤ κ⁻¹ ∧
      (∀ f : H, W.starProjection (A (R f : H)) = W.starProjection f) ∧
      ∀ (f : H) (u : W), W.starProjection (A (u : H)) = W.starProjection f → R f = u := by
  let P := W.orthogonalProjectionOnto
  let L := P.comp (A.comp W.subtypeL)
  let B := (innerSL ℝ (E := W)).comp L
  have hB (x y : W) : B x y = ⟪A (x : H),(y : H)⟫ :=
    W.inner_orthogonalProjectionOnto_eq_of_mem_right y (A (x : H))
  have hC (u : W) : κ*‖u‖^2 ≤ B u u := by rw [hB]; exact hA u
  have hCo : IsCoercive B := ⟨κ,hκ,fun u => by simpa only [pow_two,mul_assoc] using hC u⟩
  let E := hCo.continuousLinearEquivOfBilin
  let R := E.symm.toContinuousLinearMap.comp P
  have hR (f : H) : E (R f) = P f := E.apply_symm_apply _
  have hE (u : W) : E u = L u :=
    ext_inner_right ℝ fun w => hCo.continuousLinearEquivOfBilin_apply u w
  have hSol (f : H) : L (R f) = P f := (hE (R f)).symm.trans (hR f)
  have hNorm : ‖R‖ ≤ κ⁻¹ := by
    apply opNorm_le_bound _ (inv_nonneg.mpr hκ.le)
    intro f
    let ℓ := (innerSL ℝ f).comp W.subtypeL
    have hℓ : ‖ℓ‖ ≤ ‖f‖ := by
      apply opNorm_le_bound _ (norm_nonneg _)
      intro u
      change |⟪f,(u : H)⟫| ≤ ‖f‖*‖(u : H)‖
      exact abs_real_inner_le_norm _ _
    have hℓeq (w : W) : B (R f) w = ℓ w := calc
      _ = ⟪L (R f),w⟫ := rfl
      _ = ⟪P f,w⟫ := by rw [hSol f]
      _ = _ := W.inner_orthogonalProjectionOnto_eq_of_mem_right w f
    exact (solution_bound B hκ hC ℓ hℓeq).trans
      (mul_le_mul_of_nonneg_left hℓ (inv_nonneg.mpr hκ.le))
  refine ⟨R,hNorm,fun f => congrArg Subtype.val (hSol f),?_⟩
  intro f u hu
  have hP : P (A (u : H)) = P f := Subtype.ext hu
  apply E.injective
  exact (hR f).trans (hP.symm.trans (hE u).symm)

end ChaplyginBlowup.Variational

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 6500000 in
theorem exists_piolaJacobiDerivativeInverse {T : ℝ} (hT : 0 < T)
    (U J D : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2) {κ : ℝ} (hκ : 0 < κ) :
    let W := meanZeroTimeSubspace hT.le PiolaSolenoidal
    let L := piolaJacobiOperator hT.le U J D
    (∀ y : W, κ*‖y‖^2 ≤ ⟪L (y : TimeL2 T SpatialL2),(y : TimeL2 T SpatialL2)⟫_ℝ) →
    ∃ R : TimeL2 T SpatialL2 →L[ℝ] W,
      ‖R‖ ≤ κ⁻¹ ∧
      (∀ (G₀ G₁ : TimeL2 T SpatialL2),
        let g := piolaJacobiSource hT.le U J G₀ G₁
        W.starProjection (L (R g : TimeL2 T SpatialL2)) = W.starProjection g) ∧
      ∀ (G₀ G₁ : TimeL2 T SpatialL2) (y : W),
        let g := piolaJacobiSource hT.le U J G₀ G₁
        W.starProjection (L (y : TimeL2 T SpatialL2)) = W.starProjection g → R g = y := by
  intro W L hL
  obtain ⟨R,hR,hEq,hInv⟩ := exists_coercive_projectedInverse W L hκ hL
  exact ⟨R,hR,fun _ _ => hEq _,fun _ _ y hy => hInv _ y hy⟩

end ChaplyginBlowup.Acoustic
