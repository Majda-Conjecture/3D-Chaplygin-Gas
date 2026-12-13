import ChaplyginBlowup.SeedIncomingSoundFromLongitudinalRemainder
import ChaplyginBlowup.SeedPolynomialPhysicalMixedNorm

/-! The same periodic longitudinal remainder controls its velocity and the
sound component of the next incoming profile on physical space times
one angle period. The spatial-scale expenditure is fixed before Mach. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Angle Acoustic

theorem physical_mixed_incoming_sound_of_velocity_slices (b : ℕ)
    {A B R : ℝ → ℝ} (pa : HasSeedScalePowerBound A) (pb : HasSeedScalePowerBound B)
    (pr : HasSeedScalePowerBound R) {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) :
    ∃ q : ℕ, ∀ X ≥ (2:ℝ), 0 ≤ A X → 1 ≤ B X → 0 ≤ R X →
    ∀ {T μ : ℝ}, 0 < T → ∀ (c : SpaceTime → ℝ) (m : SpaceTime → Space) (F U : SoundProfile)
      {J : Set Space}, IsCompact J →
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let g (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
    let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
    let α (j : ℕ) := List.replicate j ((0,1):SpaceTime × ℝ)
    ContDiffOn ℝ ∞ g S → ContDiffOn ℝ ∞ F Ω →
    (∀ y ∈ S, y.2 ∉ J → ∀ θ, F (y,θ) = 0) →
    (∀ y ∈ S, Function.Periodic (fun θ => F (y,θ)) period ∧ averageOf period (fun θ => F (y,θ)) = 0) →
    (∀ e ∈ Ω, U e = -phaseAcousticInverse (c e.1) (m e.1) (normalizedPrimitive period (fun θ => F (e.1,θ)) e.2)) →
    (∀ (t : Icc (0:ℝ) T) i, i ≤ b → SpatialGevreySup
      (fun x => orderedDerivativeWithin S (d i) g (t,x)) H D) →
    (∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j θ, SpatialGevreyL2 (fun x =>
      orderedDerivativeWithin S (d i) (fun z => orderedDerivativeWithin Ω (α j) (fun e => (F e).fst) (z,θ)) (t,x))
      ((A X*((B X)^j*(j.factorial:ℝ)^2))*μ^2) (R X)) →
    ∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j (l : List (Fin 3)),
      let cost := μ^2*(X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2)
      ProfileMixedBounds (profileMixedJet T (fun e => (F e).fst) t i j l) cost ∧
      ProfileMixedBounds (profileMixedJet T (fun e => (U e).snd) t i j l) cost := by
  let C := (2:ℝ)^b*(‖innerSL ℝ (E := Space)‖*H*max 1 (2*period))
  let G (x : ℝ) := C*A x
  let Q (x : ℝ) := 2*max D (R x)
  have pg : HasSeedScalePowerBound G := (HasSeedScalePowerBound.const C).mul pa
  have pq : HasSeedScalePowerBound Q := (HasSeedScalePowerBound.const 2).mul ((HasSeedScalePowerBound.const D).max pr)
  obtain ⟨v,velocity⟩ := polynomial_mixed_bound_of_physical_slices (F := Space) pa pb pr
  obtain ⟨s,sound⟩ := polynomial_mixed_bound_of_physical_slices (F := ℝ) pg pb pq
  refine ⟨max v s,?_⟩
  intro X hX hA hB hR T μ hT c m F U J cJ S Ω g d α sg sf off pm form coeff rem t i hi j l cost
  have bb := zero_le_one.trans hB
  have p₀ := period_pos.le
  have mp : 0 ≤ max 1 (2*period) := zero_le_one.trans (le_max_left _ _)
  have cc : 0 ≤ C := by dsimp only [C]; positivity
  have q₀ : 0 ≤ max D (R X) := hD.trans (le_max_left _ _)
  have su := (longitudinal_inverse_primitive_on_slab p₀ hT c m U F sg sf form).1
  let weight (n : ℕ) := (B X)^n*(n.factorial:ℝ)^2
  have w₀ (n : ℕ) : 0 ≤ weight n := by dsimp only [weight]; positivity
  have wm : weight (j-1) ≤ weight j := by
    dsimp only [weight]
    exact mul_le_mul (pow_le_pow_right₀ hB (Nat.sub_le j 1))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le j 1))) 2)
      (sq_nonneg _) (pow_nonneg bb _)
  have gU := sound X hX (mul_nonneg cc hA) bb (mul_nonneg (by norm_num) q₀) hT (sq_nonneg μ)
    t i j (fun e => (U e).snd) su.snd (fun θ => by
      have bound := incoming_sound_from_longitudinal_velocity_mixed (μ := μ) period_pos hT hH
        (mul_nonneg hA (w₀ j)) q₀ cJ i j t θ m c U F sg sf off pm form
        (fun k hk => spatialGevreySup_mono hH hD le_rfl (le_max_left _ _) (coeff t k (hk.trans hi)))
        (fun k hk β => spatialGevreyL2_mono (mul_nonneg (mul_nonneg hA (w₀ _)) (sq_nonneg μ)) hR
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wm hA) (sq_nonneg μ))
          (le_max_right _ _) (rem t k (hk.trans hi) (j-1) β))
      apply spatialGevreyL2_mono (by positivity) (by positivity) _ le_rfl bound
      calc
        _ ≤ ((2:ℝ)^b*(‖innerSL ℝ (E := Space)‖*H*(max 1 (2*period)*(A X*weight j))))*μ^2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg μ)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
        _ = _ := by dsimp only [G,C,weight]; ring) l
  have gV := velocity X hX hA bb hR hT (sq_nonneg μ) t i j (fun e => (F e).fst) sf.fst (rem t i hi j) l
  have lift (n : ℕ) (hn : n ≤ max v s) :
      μ^2*(X^(n*(l.length+j+1))*((l.length+j).factorial:ℝ)^2) ≤ cost := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg μ)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans hX) (Nat.mul_le_mul_right _ hn)) (sq_nonneg _)
  exact ⟨gV.mono (lift v (le_max_left _ _)),gU.mono (lift s (le_max_right _ _))⟩

end ChaplyginBlowup.Seed
