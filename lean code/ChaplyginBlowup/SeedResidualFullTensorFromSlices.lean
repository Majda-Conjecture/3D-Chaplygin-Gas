import ChaplyginBlowup.SeedInitialMixedDerivativeTensor
import ChaplyginBlowup.SeedDifferentiatedScalarProfile
import ChaplyginBlowup.SeedCompletedStateFixedAngle
import ChaplyginBlowup.SeedSpatialAngularCylinder

/-! Integrate the fixed-angle energy of a residual over one period
before recovering the full spatial-angular tensor.  Only spatial L²
is needed for this step, including at the two endpoints in time. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Angle Sobolev

theorem full_cylinder_tensor_of_spatial_slices {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {T A R : ℝ}
    (ht : 0 < T) (ha : 0 ≤ A) (hr : 0 ≤ R) (U : SpaceTime × ℝ → E) (t : Icc (0:ℝ) T)
    (i n : ℕ) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let D := orderedDerivativeWithin Ω (List.replicate i (((1,0):SpaceTime),(0:ℝ))) U
    let F (y : Space × ℝ) := D ((t,y.1),y.2)
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) period))
    ContDiffOn ℝ ∞ U Ω →
    (∀ j θ, SpatialGevreyL2 (profileTimeAngleSlice T U t i j θ) (A*(R^j*(j.factorial:ℝ)^2)) R) →
    MemLp (iteratedFDeriv ℝ n F) 2 ν ∧ eLpNorm (iteratedFDeriv ℝ n F) 2 ν ≤
      ENNReal.ofReal ((Real.sqrt period*A)*((4*R)^n*(n.factorial:ℝ)^2)) := by
  intro Ω D F ν smooth grades
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  have sd : ContDiffOn ℝ ∞ D Ω := orderedDerivativeWithin_contDiffOn (unique.prod uniqueDiffOn_univ) smooth _
  have embed : ContDiff ℝ ∞ (fun y : Space × ℝ => (((t:ℝ),y.1),y.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have sf : ContDiff ℝ ∞ F := contDiffOn_univ.mp (sd.comp embed.contDiffOn
    (fun y _ => ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩))
  let K := A*(R^n*(n.factorial:ℝ)^2)
  have kn : 0 ≤ K := mul_nonneg ha (mul_nonneg (pow_nonneg hr _) (sq_nonneg _))
  have words (l : List (Fin 3)) (j : ℕ) (len : l.length+j=n) :
      let G (y : Space × ℝ) := coordinateJet (fun x => iteratedDeriv j (fun θ => F (x,θ)) y.2) l y.1
      MemLp G 2 ν ∧ lpNorm G 2 ν ≤ Real.sqrt period*K := by
    intro G
    have eq : G = profileMixedJet T U t i j l := by
      funext y
      have angle : (fun x => iteratedDeriv j (fun θ => F (x,θ)) y.2) =
          fun x : Space => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) D ((t,x),y.2) :=
        funext fun x => (closedProfile_angleJet_eq_iteratedDeriv unique sd j
          (z := (t,x)) ⟨t.property,mem_univ _⟩ y.2).symm
      exact congrArg (fun f : Space → E => coordinateJet f l y.1) angle
    rw [eq]
    apply periodCylinder_l2_of_spatial_slices (F := profileMixedJet T U t i j l)
      (continuous_mixed_coordinate_angle_jet ht sd t.val t.property j l) period_pos.le kn
    intro θ _
    rw [physical_profile_fixed_angle_word ht t i j θ l smooth]
    obtain ⟨member,bound⟩ := grades j θ l
    have fac : (l.length.factorial:ℝ)*(j.factorial:ℝ) ≤ (n.factorial:ℝ) := by
      rw [← len]
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add l.length j)
    refine ⟨member,bound.trans ?_⟩
    calc
      _ = (A*R^n)*((l.length.factorial:ℝ)*(j.factorial:ℝ))^2 := by rw [← len,pow_add]; ring
      _ ≤ (A*R^n)*(n.factorial:ℝ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) fac 2) (mul_nonneg ha (pow_nonneg hr _))
      _ = K := mul_assoc _ _ _
  obtain ⟨member,bound⟩ := initial_fullJet_of_mixed_coordinates sf ν n words
  refine ⟨member,(ofReal_lpNorm member).symm.le.trans (ENNReal.ofReal_le_ofReal (bound.trans_eq ?_))⟩
  dsimp only [K]
  rw [mul_pow]
  ring

end ChaplyginBlowup.Seed
