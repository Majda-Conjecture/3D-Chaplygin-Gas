import ChaplyginBlowup.RayMaterialUniqueness
import ChaplyginBlowup.SoundProfileReflection

/-! Uniqueness for the zero-data transverse equation under simultaneous
space and angle reflection, including both time endpoints. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray

theorem transverse_reflect_of_zero_data {T : ℝ} (hT : 0 < T)
    (X v : SpaceTime → Space) (B : SpaceTime → Space →L[ℝ] Space)
    (G κ : SpaceTime × ℝ → Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ 1 X S →
    (∀ t ∈ I, ∀ x, ∃ a, X (t,a) = x) →
    (∀ t ∈ I, ∀ a, HasDerivWithinAt (fun s => X (s,a)) (v (t,X (t,a))) I t) →
    (∀ z ∈ S, v (soundSpaceReflect z) = -v z) →
    ContinuousOn B S → (∀ z ∈ S, B (soundSpaceReflect z) = B z) →
    ContinuousOn G Ω → (∀ e ∈ Ω, G (soundProfileInputReflect e) = -G e) →
    DifferentiableOn ℝ κ Ω → (∀ x θ, κ ((0,x),θ) = 0) →
    (∀ e ∈ Ω, fderivWithin ℝ (fun z => κ (z,e.2)) S e.1 (1,v e.1) =
      B e.1 (κ e)+G e) →
    ∀ e ∈ Ω, κ (soundProfileInputReflect e) = -κ e := by
  intro I S Ω sX onto flow odd sB even sG oddG sk initial law
  let R := soundSpaceReflect
  have maps : MapsTo R S S := fun _ hz => ⟨hz.1,mem_univ _⟩
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have slice (θ : ℝ) : DifferentiableOn ℝ (fun z => κ (z,θ)) S :=
    sk.comp (differentiable_id.prodMk (differentiable_const θ)).differentiableOn
      (fun _ hz => ⟨hz,mem_univ θ⟩)
  rintro ⟨z,θ⟩ he
  let q (y : SpaceTime) := κ (y,-θ)
  let u (y : SpaceTime) := -q (R y)
  have su : DifferentiableOn ℝ u S :=
    ((slice (-θ)).comp R.differentiable.differentiableOn maps).neg
  have reflected (y : SpaceTime) (hy : y ∈ S) :
      fderivWithin ℝ u S y (1,v y) = B y (u y)+G (y,θ) := by
    have der := (((slice (-θ)) (R y) (maps hy)).hasFDerivWithinAt.comp y
      R.hasFDerivAt.hasFDerivWithinAt maps).neg
    have rdir : R (1,v y) = (1,v (R y)) := Prod.ext rfl (odd y hy).symm
    have src : G (R y,-θ) = -G (y,θ) := oddG (y,θ) ⟨hy,mem_univ θ⟩
    have du : fderivWithin ℝ u S y = -((fderivWithin ℝ q S (R y)).comp R) :=
      der.fderivWithin (unique y hy)
    rw [du]
    change -((fderivWithin ℝ q S (R y)) (R (1,v y))) = B y (-(q (R y)))+G (y,θ)
    rw [rdir,show (fderivWithin ℝ q S (R y)) (1,v (R y)) =
      B (R y) (q (R y))+G (R y,-θ) from law (R y,-θ) ⟨maps hy,mem_univ _⟩,even y hy,src,map_neg]
    abel
  have same := particleMaterial_eqOn_of_sameCauchyProblem hT (X := X) (v := v) (B := B)
    (F := fun y => G (y,θ)) (U := u) (V := fun y => κ (y,θ)) sX onto flow sB
    (sG.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy,mem_univ _⟩))
    su (slice θ) reflected (fun y hy => law (y,θ) ⟨hy,mem_univ _⟩)
    (fun x => by change -κ ((0,-x),-θ) = κ ((0,x),θ); rw [initial,initial,neg_zero])
  have value : -κ (R z,-θ) = κ (z,θ) := same he.1
  exact (neg_eq_iff_eq_neg.mp value)

end ChaplyginBlowup.Seed
