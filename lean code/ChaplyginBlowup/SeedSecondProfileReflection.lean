import ChaplyginBlowup.SeedAmplitudeReflection
import ChaplyginBlowup.SeedAngularPrimitiveGevrey
import ChaplyginBlowup.SeedFirstAcousticClosedReadout

/-! The first longitudinal profile has odd velocity and even sound
speed under the simultaneous spatial and angular reflection. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray Angle

theorem fderiv_odd_of_even {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}
    (hf : Differentiable ℝ f) (he : Function.Even f) (x : Space) :
    fderiv ℝ f (-x) = -fderiv ℝ f x := by
  let N : Space →L[ℝ] Space := -ContinuousLinearMap.id ℝ Space
  have hN : HasFDerivAt (fun y : Space => -y) N x := (hasFDerivAt_id x).neg
  have h := ((hf (-x)).hasFDerivAt.comp x hN).fderiv
  change fderiv ℝ (fun y : Space => f (-y)) x = _ at h
  rw [funext he] at h
  apply ContinuousLinearMap.ext
  intro d
  have hd := congrArg (fun A : Space →L[ℝ] E => A d) h
  have he' : (fderiv ℝ f x) d = -((fderiv ℝ f (-x)) d) := by
    simpa only [N,comp_apply,neg_apply,id_apply,map_neg] using hd
  simp only [neg_apply,he',neg_neg]

theorem normalizedPrimitive_seedProfile_even {ν : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1) :
    Function.Even (normalizedPrimitive Angle.period (Angle.profile ν)) := by
  intro θ
  have h := normalizedPrimitive_reflected_angle Angle.period_pos (-ContinuousLinearMap.id ℝ ℝ)
    (Angle.profile_smooth hν hν₁).continuous (Angle.profile_periodic hν hν₁)
    (averageOf_profile_eq_zero hν hν₁) θ
  simp only [neg_apply,id_apply,Angle.profile_odd,neg_neg] at h
  exact h.symm

set_option maxHeartbeats 11500000 in
theorem seedSecondProfile_reflect_of_formulas {I : Set ℝ} {g : ℝ → ℝ} (hg : Function.Even g)
    {v m a : SpaceTime → Space} {c : SpaceTime → ℝ} {P₂ : SoundProfile} :
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (z : SpaceTime) := fderiv ℝ (fun y => c (z.1,y)) z.2 (a z)/c z-spatialDivergence a z
    (∀ t ∈ I, Differentiable ℝ (fun x => v (t,x)) ∧ Function.Odd (fun x => v (t,x))) →
    (∀ t ∈ I, Differentiable ℝ (fun x => c (t,x)) ∧ Function.Even (fun x => c (t,x))) →
    (∀ t ∈ I, Differentiable ℝ (fun x => a (t,x)) ∧ Function.Even (fun x => a (t,x))) →
    (∀ t ∈ I, Function.Even (fun x => m (t,x))) →
    (∀ w ∈ Ω, (P₂ w).fst = (g w.2*d w.1/‖m w.1‖^2) • m w.1) →
    (∀ w ∈ Ω, (P₂ w).snd =
      (2*⟪m w.1,velocityJacobian v w.1 (a w.1)⟫/(c w.1*‖m w.1‖^2))*g w.2) →
    ∀ w ∈ Ω, P₂ (soundProfileInputReflect w) = soundStateReflect (P₂ w) := by
  intro S Ω d hv hc ha hm hP₂v hP₂c
  rintro ⟨⟨t,x⟩,θ⟩ hw
  have ht := hw.1.1
  let z : SpaceTime := (t,x)
  let y : SpaceTime := (t,-x)
  have hy : (y,-θ) ∈ Ω := ⟨⟨ht,mem_univ _⟩,mem_univ _⟩
  have hc' : c y = c z := (hc t ht).2 x
  have ha' : a y = a z := (ha t ht).2 x
  have hm' : m y = m z := hm t ht x
  have hJ : velocityJacobian v y = velocityJacobian v z :=
    fderiv_even_of_odd (hv t ht).1 (hv t ht).2 x
  have hcD : fderiv ℝ (fun q => c (t,q)) (-x) = -fderiv ℝ (fun q => c (t,q)) x :=
    fderiv_odd_of_even (hc t ht).1 (hc t ht).2 x
  have haD : fderiv ℝ (fun q => a (t,q)) (-x) = -fderiv ℝ (fun q => a (t,q)) x :=
    fderiv_odd_of_even (ha t ht).1 (ha t ht).2 x
  have hDiv : spatialDivergence a y = -spatialDivergence a z := by
    change divergence (fun q => a (t,q)) (-x) = -divergence (fun q => a (t,q)) x
    rw [VectorPotential.divergence_eq_coordinate_sum,VectorPotential.divergence_eq_coordinate_sum,haD]
    simp only [neg_apply,PiLp.neg_apply,Finset.sum_neg_distrib]
  have hd : d y = - d z := by
    change (fderiv ℝ (fun q => c (t,q)) (-x) (a y))/c y-spatialDivergence a y =
      -((fderiv ℝ (fun q => c (t,q)) x (a z))/c z-spatialDivergence a z)
    rw [hcD,neg_apply,ha',hc',hDiv,neg_div]
    abel
  change P₂ (y,-θ) = soundStateReflect (P₂ (z,θ))
  apply Prod.ext
  · change (P₂ (y,-θ)).fst = -(P₂ (z,θ)).fst
    rw [hP₂v _ hy,hP₂v _ hw]
    change (g (-θ)*d y/‖m y‖^2) • m y = -((g θ*d z/‖m z‖^2) • m z)
    rw [show g (-θ) = g θ from hg θ,hd,hm',mul_neg,neg_div,neg_smul]
  · change (P₂ (y,-θ)).snd = (P₂ (z,θ)).snd
    rw [hP₂c _ hy,hP₂c _ hw]
    change (2*⟪m y,velocityJacobian v y (a y)⟫/(c y*‖m y‖^2))*g (-θ) =
      (2*⟪m z,velocityJacobian v z (a z)⟫/(c z*‖m z‖^2))*g θ
    rw [show g (-θ) = g θ from hg θ,hm',hJ,ha',hc']

end ChaplyginBlowup.Seed
