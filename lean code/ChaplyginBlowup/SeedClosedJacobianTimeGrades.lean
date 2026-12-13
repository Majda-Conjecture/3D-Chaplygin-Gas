import ChaplyginBlowup.ClosedSlabSpatialJacobianTime
import ChaplyginBlowup.SeedGevreySpatialSupProducts

/-! All closed time orders of the actual spatial Jacobian, including
time endpoints. The force in the normal transport uses this Jacobian. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem spatialJacobian_time_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) (u : SpaceTime → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
    let J (z : SpaceTime) := fderiv ℝ (fun x => u (z.1,x)) z.2
    ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ J S ∧
      ∀ n, EqOn (orderedDerivativeWithin S (d n) J)
        (fun z => fderiv ℝ (fun x => orderedDerivativeWithin S (d n) u (z.1,x)) z.2) S := by
  intro S d J hu
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨(closedSlab_spatialJacobian_time_derivative hT hu).1,?_⟩
  intro n
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro z hz
    let U := orderedDerivativeWithin S (d n) u
    have sm : ContDiffOn ℝ ∞ U S := orderedDerivativeWithin_contDiffOn hS hu (d n)
    change fderivWithin ℝ (orderedDerivativeWithin S (d n) J) S z (1,0) = _
    rw [fderivWithin_congr' ih hz]
    exact (closedSlab_spatialJacobian_time_derivative hT sm).2 z hz

theorem spatialJacobian_time_sup_grade {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T R A : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (hR : 0 ≤ R) (n : ℕ) (t : Icc (0:ℝ) T)
    (u : SpaceTime → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let d := List.replicate n ((1,0):SpaceTime)
    let J (z : SpaceTime) := fderiv ℝ (fun x => u (z.1,x)) z.2
    ContDiffOn ℝ ∞ u S →
    SpatialGevreySup (fun x => orderedDerivativeWithin S d u (t,x)) A R →
    SpatialGevreySup (fun x => orderedDerivativeWithin S d J (t,x)) (12*R*A) (4*R) := by
  intro S d J hu g
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sm : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S d u (t,x)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hS hu d).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have read (x : Space) := (spatialJacobian_time_jet hT u hu).2 n
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  change ∀ x : Space, orderedDerivativeWithin S d J (t,x) =
    fderiv ℝ (fun y => orderedDerivativeWithin S d u (t,y)) x at read
  simp_rw [read]
  exact g.of_fderiv sm hA hR

end ChaplyginBlowup.Seed
