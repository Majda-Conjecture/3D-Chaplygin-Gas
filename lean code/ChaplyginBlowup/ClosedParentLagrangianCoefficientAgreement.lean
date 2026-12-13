import ChaplyginBlowup.ClosedPhaseCoefficientAgreement
import ChaplyginBlowup.Ray

/-! The same initialized particle homeomorphisms preserve the coefficients
and the leading amplitude equation of the finite profile recursion. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Acoustic
open Ray

/-- Read the Lagrangian coefficient identities on the full closed window.
The mixed derivative budgets then transfer with `ProfileTotalJetBound.congr_closed`. -/
theorem physicalFlow_coefficients_eqOn_of_closed_homeomorphisms
    {T : ℝ} {Φ Ψ : ℝ → Space ≃ₜ Space} (h : EqOn Ψ Φ (Icc 0 T))
    {v V : SpaceTime → Space} {c C : SpaceTime → ℝ} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let X' (z : SpaceTime) := Ψ z.1 z.2
    let Y' (z : SpaceTime) := (Ψ z.1).symm z.2
    EqOn V v S → EqOn C c S →
    EqOn X' X S ∧ EqOn Y' Y S ∧
    EqOn (velocityJacobian X') (velocityJacobian X) S ∧
    EqOn (velocityJacobian Y') (velocityJacobian Y) S ∧
    EqOn (velocityJacobian Y' ∘ flowLift X') (velocityJacobian Y ∘ flowLift X) S ∧
    EqOn (V ∘ flowLift X') (v ∘ flowLift X) S ∧
    EqOn (C ∘ flowLift X') (c ∘ flowLift X) S := by
  intro S X Y X' Y' hV hC
  have hX : EqOn X' X S := fun z hz =>
    congrArg (fun M : Space ≃ₜ Space => M z.2) (h hz.1)
  have hY : EqOn Y' Y S := fun z hz =>
    congrArg (fun M : Space ≃ₜ Space => M.symm z.2) (h hz.1)
  have jac {f g : SpaceTime → Space} (same : EqOn f g S) :
      EqOn (velocityJacobian f) (velocityJacobian g) S := fun z hz =>
    congrArg (fun F : Space → Space => fderiv ℝ F z.2) (eq_spatial_slice_of_eqOn same hz.1)
  have lift {E : Type} {f g : SpaceTime → E} (same : EqOn f g S) :
      EqOn (f ∘ flowLift X') (g ∘ flowLift X) S := by
    intro z hz
    have hm : flowLift X' z ∈ S := ⟨hz.1,mem_univ _⟩
    simpa only [Function.comp_apply,flowLift,hX hz] using same hm
  exact ⟨hX,hY,jac hX,jac hY,lift (jac hY),lift hV,lift hC⟩

/-- Preserve the material equation for the very same leading amplitude
when the finite inverse is formed with the ambient velocity representative. -/
theorem leadingAmplitude_material_equation_of_closed_velocity_agreement
    {T : ℝ} {V v normal a₁ : SpaceTime → Space}
    (hV : EqOn V v (Icc 0 T ×ˢ (univ : Set Space))) :
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    (∀ z ∈ Si, materialDerivative v a₁ z = amplitudeRhs (velocityJacobian v z) (normal z) (a₁ z)) →
    ∀ z ∈ Si, materialDerivative V a₁ z = amplitudeRhs (velocityJacobian V z) (normal z) (a₁ z) := by
  intro Si h z hz
  have ht := Ioo_subset_Icc_self hz.1
  have he : V z = v z := hV ⟨ht,hz.2⟩
  have hj : velocityJacobian V z = velocityJacobian v z :=
    congrArg (fun F : Space → Space => fderiv ℝ F z.2) (eq_spatial_slice_of_eqOn hV ht)
  simpa only [materialDerivative,he,hj] using h z hz

end ChaplyginBlowup.Acoustic
