import ChaplyginBlowup.SoundEnthalpyPhysicalHessianReadout

/-! The parent curvature is read on its own physical spatial slices. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 7500000 in
/-- Sum the signed Hessian budgets using the actual spatial slices. -/
theorem preparedPacket_enthalpyHessian_le_of_spatial_split
    {T freq Kparent Kleading Cerror : ℝ} {U₀ U : SpaceTime → Space × ℝ}
    (leading : SpaceTime → Space →L[ℝ] Space) :
    let I := Icc (0:ℝ) T
    let J (V : SpaceTime → Space × ℝ) (t : I) (x : Space) :=
      fderiv ℝ (gradient (fun y : Space => (1-((V (t,y)).snd)^2)/2)) x
    (∀ (t : I) (x q : Space), ⟪J U₀ t x q,q⟫ ≤ Kparent*‖q‖^2) →
    (∀ (t : I) (x q : Space), ⟪leading (t,x) q,q⟫ ≤ Kleading*‖q‖^2) →
    (∀ (t : I) x, ‖J U t x-J U₀ t x-leading (t,x)‖ ≤ Cerror*(freq⁻¹+(freq^2)⁻¹)) →
    ∀ (t : I) (x q : Space), ⟪J U t x q,q⟫ ≤
      (Kparent+Kleading+Cerror*(freq⁻¹+(freq^2)⁻¹))*‖q‖^2 := by
  intro I J hParent hLeading hError t x q
  let E := J U t x-J U₀ t x-leading (t,x)
  have hSplit : J U t x = J U₀ t x+leading (t,x)+E := by
    dsimp only [E]
    abel
  have hBound : ⟪E q,q⟫ ≤ (Cerror*(freq⁻¹+(freq^2)⁻¹))*‖q‖^2 := by
    calc
      _ ≤ |⟪E q,q⟫| := le_abs_self _
      _ ≤ ‖E q‖*‖q‖ := abs_real_inner_le_norm _ _
      _ ≤ ((Cerror*(freq⁻¹+(freq^2)⁻¹))*‖q‖)*‖q‖ :=
        mul_le_mul_of_nonneg_right (E.le_of_opNorm_le (hError t x) q) (norm_nonneg _)
      _ = _ := by ring
  rw [hSplit]
  simp only [add_apply,inner_add_left]
  exact (add_le_add (add_le_add (hParent t x q) (hLeading t x q)) hBound).trans_eq (by ring)

set_option maxHeartbeats 1600000 in
/-- Transfer the slice bound to the physical approximate representative.
The parent curvature is read directly on the actual spatial slices. -/
theorem preparedPacket_physicalEnthalpyHessian_le_of_parentSpatialHessian
    {T freq Kparent Kleading Cerror : ℝ} {c : SpaceTime → ℝ} {U₀ U : SpaceTime → Space × ℝ}
    (leading : SpaceTime → Space →L[ℝ] Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let H := velocityJacobian (spatialGradient (chaplyginEnthalpy (fun z => (c z)⁻¹)))
    let J (V : SpaceTime → Space × ℝ) (t : I) (x : Space) :=
      fderiv ℝ (gradient (fun y : Space => (1-((V (t,y)).snd)^2)/2)) x
    (∀ z ∈ S, DifferentiableAt ℝ c z) →
    EqOn c (Prod.snd ∘ U) S →
    (∀ (t : I) (x q : Space), ⟪J U₀ t x q,q⟫ ≤ Kparent*‖q‖^2) →
    (∀ (t : I) (x q : Space), ⟪leading (t,x) q,q⟫ ≤ Kleading*‖q‖^2) →
    (∀ (t : I) x, ‖J U t x-J U₀ t x-leading (t,x)‖ ≤ Cerror*(freq⁻¹+(freq^2)⁻¹)) →
    ∀ (t : I) (x q : Space), ⟪H (t,x) q,q⟫ ≤
      (Kparent+Kleading+Cerror*(freq⁻¹+(freq^2)⁻¹))*‖q‖^2 := by
  intro I S H J hDiff hEq hParent hLeading hError t x q
  have hAt (y : Space) : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ y⟩
  have hCur : H (t,x) = J U t x :=
    @velocityJacobian_spatialGradient_enthalpy_of_slice_representative (Prod.snd ∘ U) c
      t x (fun y => hDiff _ (hAt y)) (fun y => hEq (hAt y))
  rw [hCur]
  exact @preparedPacket_enthalpyHessian_le_of_spatial_split
    T freq Kparent Kleading Cerror U₀ U leading hParent hLeading hError t x q

end ChaplyginBlowup.Acoustic
