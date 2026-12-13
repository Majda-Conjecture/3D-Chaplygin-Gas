import ChaplyginBlowup.SoundEnthalpyPhysicalHessianReadout
import ChaplyginBlowup.PreparedPacketCurvatureMargin

/-! Transfer the finite profile's signed spatial Hessian split to the
physical closed representatives used by the Newton trial. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 7500000 in
theorem preparedPacket_physicalEnthalpyHessian_le_of_closedSplit
    {T freq Kparent Kleading Cerror : ℝ} {c₀ c : SpaceTime → ℝ} {U₀ U : SpaceTime → Space × ℝ}
    (leading : SpaceTime → Space →L[ℝ] Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let H (s : SpaceTime → ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy (fun z => (s z)⁻¹)))
    let J (V : SpaceTime → Space × ℝ) (t : I) (x : Space) :=
      fderiv ℝ (gradient (fun y : Space => (1-((V (t,y)).snd)^2)/2)) x
    (∀ z ∈ S, DifferentiableAt ℝ c₀ z ∧ DifferentiableAt ℝ c z) →
    EqOn c₀ (Prod.snd ∘ U₀) S → EqOn c (Prod.snd ∘ U) S →
    (∀ (t : I) (x q : Space), ⟪H c₀ (t,x) q,q⟫ ≤ Kparent*‖q‖^2) →
    (∀ (t : I) (x q : Space), ⟪leading (t,x) q,q⟫ ≤ Kleading*‖q‖^2) →
    (∀ (t : I) x, ‖J U t x-J U₀ t x-leading (t,x)‖ ≤ Cerror*(freq⁻¹+(freq^2)⁻¹)) →
    ∀ (t : I) (x q : Space), ⟪H c (t,x) q,q⟫ ≤
      (Kparent+Kleading+Cerror*(freq⁻¹+(freq^2)⁻¹))*‖q‖^2 := by
  intro I S H J hDiff hEq₀ hEq hParent hLeading hError t x q
  have hAt (y : Space) : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ y⟩
  have hOld : H c₀ (t,x) = J U₀ t x := velocityJacobian_spatialGradient_enthalpy_of_slice_representative
    t x (fun y => (hDiff _ (hAt y)).1) (fun y => hEq₀ (hAt y))
  have hCur : H c (t,x) = J U t x := velocityJacobian_spatialGradient_enthalpy_of_slice_representative
    t x (fun y => (hDiff _ (hAt y)).2) (fun y => hEq (hAt y))
  let E := J U t x-J U₀ t x-leading (t,x)
  have hSplit : H c (t,x) = H c₀ (t,x)+leading (t,x)+E := by
    rw [hOld,hCur]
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

end ChaplyginBlowup.Acoustic
