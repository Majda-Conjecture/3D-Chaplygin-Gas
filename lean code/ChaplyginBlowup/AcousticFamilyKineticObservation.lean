import ChaplyginBlowup.AcousticFamilyEnergyCurve
import ChaplyginBlowup.AcousticKineticSpatialObservation

/-! The jointly counted kinetic norm of the original closed-time spatial
representatives and its convergence under the physical approximations. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

variable {A : Type*} [Fintype A]

/-- Take the joint Hilbert norm of the acoustic pairs at one given time. -/
def familyKineticObservation (P : A → ScalarL2) (Q : A → SpatialL2) : ℝ≥0∞ :=
  (∑ a, ‖acousticScalarInsert (P a)+acousticVectorInsert (Q a)‖ₑ^2)^((2:ℝ)⁻¹)

/-- Identify the exact array observation from the actual pressure and gradient. -/
theorem familyKineticSliceNorm_eq_of_representatives (U : A → Variables ℝ) (t : ℝ)
    (P : A → ScalarL2) (Q : A → SpatialL2)
    (hP : ∀ a, (fun x => (U a).p (t,x)) =ᵐ[volume] P a)
    (hQ : ∀ a, (fun x => (U a).q (t,x)) =ᵐ[volume] Q a) :
    familyKineticSliceNorm U t = familyKineticObservation P Q := by
  have hm (a : A) : AEStronglyMeasurable (fun x => (U a).kinetic (t,x)) volume := by
    have hp := (Lp.aestronglyMeasurable (P a)).congr (hP a).symm
    have hq := (Lp.aestronglyMeasurable (Q a)).congr (hQ a).symm
    exact ((hp.aemeasurable.pow_const (2:ℕ)).add (hq.norm.aemeasurable.pow_const (2:ℕ))).sqrt.aestronglyMeasurable
  change eLpNorm (componentNorm fun a x => (U a).kinetic (t,x)) 2 volume = _
  rw [componentNorm_l2_eq_rpow _ _ hm]
  unfold familyKineticObservation
  exact congrArg (fun b : ℝ≥0∞ => b^((2:ℝ)⁻¹))
    (Finset.sum_congr rfl fun a _ => congrArg (fun b : ℝ≥0∞ => b^2)
      (kinetic_norm_eq_of_spatial_representatives (U a) t (P a) (Q a) (hP a) (hQ a)))

/-- Strong convergence of the closed-time representatives preserves
the joint kinetic observation. -/
theorem familyKineticObservation_tendsto {J : Type*} {l : Filter J}
    {P : A → ScalarL2} {Q : A → SpatialL2} {P' : J → A → ScalarL2} {Q' : J → A → SpatialL2}
    (hP : ∀ a, Tendsto (fun n => P' n a) l (𝓝 (P a)))
    (hQ : ∀ a, Tendsto (fun n => Q' n a) l (𝓝 (Q a))) :
    Tendsto (fun n => familyKineticObservation (P' n) (Q' n)) l (𝓝 (familyKineticObservation P Q)) := by
  have h (a : A) : Tendsto (fun n => ‖acousticScalarInsert (P' n a)+acousticVectorInsert (Q' n a)‖ₑ)
      l (𝓝 ‖acousticScalarInsert (P a)+acousticVectorInsert (Q a)‖ₑ) :=
    ((((acousticScalarInsert.continuous.tendsto (P a)).comp (hP a))).add
      ((acousticVectorInsert.continuous.tendsto (Q a)).comp (hQ a))).enorm
  have hSq (a : A) : Tendsto (fun n => ‖acousticScalarInsert (P' n a)+acousticVectorInsert (Q' n a)‖ₑ^2)
      l (𝓝 (‖acousticScalarInsert (P a)+acousticVectorInsert (Q a)‖ₑ^2)) := by
    simpa only [Function.comp_def,ENNReal.rpow_two] using
      ((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp (h a)
  unfold familyKineticObservation
  exact ((ENNReal.continuous_rpow_const (y := (2:ℝ)⁻¹)).tendsto _).comp
    (tendsto_finsetSum Finset.univ (fun a _ => hSq a))

end ChaplyginBlowup.Acoustic
