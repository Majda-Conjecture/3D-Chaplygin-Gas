import ChaplyginBlowup.RayMaterialUniqueness
import ChaplyginBlowup.SeedRayGeometryReflection
import ChaplyginBlowup.SeedRayCoefficientGevrey
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime
import ChaplyginBlowup.SoundProfileReflection
import ChaplyginBlowup.AngleProfile

/-! The first amplitude inherits its initial evenness by uniqueness
along the same particle flow. The angular profile is odd. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray

theorem rayAmplitudeCoefficient_continuous_even {T : ℝ} (hT : 0 < T)
    {v m : SpaceTime → Space} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let B (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) (m z)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → (∀ z ∈ S, m z ≠ 0) →
    (∀ t ∈ I, Function.Odd (fun x => v (t,x))) →
    (∀ t ∈ I, Function.Even (fun x => m (t,x))) →
    ContinuousOn B S ∧ ∀ z ∈ S, B (soundSpaceReflect z) = B z := by
  intro I S B hv hm hM hOdd hEven
  let J := velocityJacobian v
  have hJ : ContDiffOn ℝ ∞ J S := (closedSlab_spatialJacobian_time_derivative hT hv).1
  have hInv : ContDiffOn ℝ ∞ (fun z => (‖m z‖^2)⁻¹) S := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (hm.inner ℝ hm).inv (fun z hz => by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hM z hz)))
  have hP : ContDiffOn ℝ ∞ (phaseLongitudinal ∘ m) S :=
    hInv.smul (((toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).contDiff.comp_contDiffOn hm).clm_comp
      ((innerSL ℝ (E := Space)).contDiff.comp_contDiffOn hm))
  have hB : ContinuousOn B S := (((hP.clm_comp hJ).const_smul (2:ℝ)).sub hJ).continuousOn
  have hBsym (z : SpaceTime) (hz : z ∈ S) : B (soundSpaceReflect z) = B z := by
    have hv' : Differentiable ℝ (fun x => v (z.1,x)) :=
      (contDiffOn_univ.mp (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨hz.1,mem_univ x⟩))).differentiable (by simp)
    have hJr : J (soundSpaceReflect z) = J z := fderiv_even_of_odd hv' (hOdd z.1 hz.1) z.2
    change rayAmplitudeCoefficient (J (soundSpaceReflect z)) (m (z.1,-z.2)) =
      rayAmplitudeCoefficient (J z) (m z)
    have he : m (z.1,-z.2) = m z := hEven z.1 hz.1 z.2
    rw [hJr,he]
  exact ⟨hB,hBsym⟩

set_option maxHeartbeats 9000000 in
theorem seedAmplitude_even_on_closedSlab {T : ℝ} (hT : 0 < T)
    {X v m a : SpaceTime → Space} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ a S →
    ContDiffOn ℝ 1 X S →
    (∀ t ∈ I, ∀ x, ∃ y, X (t,y) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    (∀ t ∈ I, Function.Odd (fun x => v (t,x))) →
    (∀ t ∈ I, Function.Even (fun x => m (t,x))) →
    (∀ z ∈ S, m z ≠ 0) → Function.Even (fun x => a (0,x)) →
    (∀ z ∈ S, fderivWithin ℝ a S z (1,v z) =
      amplitudeRhs (fderiv ℝ (fun x => v (z.1,x)) z.2) (m z) (a z)) →
    ∀ t ∈ I, Function.Even (fun x => a (t,x)) := by
  intro I S hv hm ha hX hOnto hXdot hOdd hEven hM hInitial hLaw
  let R := soundSpaceReflect
  let J (z : SpaceTime) := fderiv ℝ (fun x => v (z.1,x)) z.2
  let B (z : SpaceTime) := rayAmplitudeCoefficient (J z) (m z)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hR : MapsTo R S S := fun z hz => ⟨hz.1,mem_univ _⟩
  obtain ⟨hB,hBsym⟩ := rayAmplitudeCoefficient_continuous_even hT hv hm hM hOdd hEven
  have hAR (z : SpaceTime) (hz : z ∈ S) :
      fderivWithin ℝ (a ∘ R) S z (1,v z) = B z ((a ∘ R) z)+0 := by
    have hD := (((ha.differentiableOn (by simp)) (R z) (hR hz)).hasFDerivWithinAt.comp z
      R.hasFDerivAt.hasFDerivWithinAt hR).fderivWithin (hS z hz)
    have hV : R (1,v z) = (1,v (R z)) := by
      change ((1:ℝ),-v z) = (1,v (z.1,-z.2))
      have he : v (z.1,-z.2) = -v z := hOdd z.1 hz.1 z.2
      rw [he]
    rw [hD,comp_apply,hV,hLaw (R z) (hR hz),add_zero,← rayAmplitudeCoefficient_apply]
    change B (R z) (a (R z)) = B z (a (R z))
    rw [show B (R z) = B z from hBsym z hz]
  have hA (z : SpaceTime) (hz : z ∈ S) : fderivWithin ℝ a S z (1,v z) = B z (a z)+0 := by
    rw [hLaw z hz,add_zero,rayAmplitudeCoefficient_apply]
  have he := particleMaterial_eqOn_of_sameCauchyProblem hT (X := X) (v := v) (B := B)
    (F := 0) (U := a ∘ R) (V := a) hX hOnto hXdot hB continuousOn_const
    ((ha.comp R.contDiff.contDiffOn hR).differentiableOn (by simp)) (ha.differentiableOn (by simp))
    hAR hA hInitial
  intro t ht x
  exact he (show (t,x) ∈ S from ⟨ht,mem_univ x⟩)

theorem seedFirstProfile_reflect {I : Set ℝ} {a : SpaceTime → Space}
    (hA : ∀ t ∈ I, Function.Even (fun x => a (t,x))) (ν : ℝ) :
    let P : SoundProfile := fun w => (Angle.profile ν w.2 • a w.1,0)
    ∀ w ∈ (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ),
      P (soundProfileInputReflect w) = soundStateReflect (P w) := by
  rintro P ⟨⟨t,x⟩,θ⟩ hw
  change (Angle.profile ν (-θ) • a (t,-x),(0:ℝ)) =
    (-(Angle.profile ν θ • a (t,x)),(0:ℝ))
  have he : a (t,-x) = a (t,x) := hA t hw.1.1 x
  rw [Angle.profile_odd,he,neg_smul]

end ChaplyginBlowup.Seed
