import ChaplyginBlowup.SeedIncomingVelocityFromLongitudinalSound
import ChaplyginBlowup.SeedPolynomialPhysicalMixedNorm

/-! Physical mixed norms of the next velocity and the scalar remainder
that gives it. The polynomial of the spatial scale is selected before
Mach; time derivatives retain their additional smallness. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem physical_mixed_incoming_velocity_of_sound_slices (b : ℕ)
    {A B R : ℝ → ℝ} (pa : HasSeedScalePowerBound A) (pb : HasSeedScalePowerBound B)
    (pr : HasSeedScalePowerBound R) {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) :
    ∃ q : ℕ, ∀ X ≥ (2:ℝ), 0 ≤ A X → 1 ≤ B X → 0 ≤ R X →
    ∀ {T μ : ℝ}, 0 < T → 0 ≤ μ → μ ≤ 1 →
    ∀ (c : SpaceTime → ℝ) (m : SpaceTime → Space) (F U : SoundProfile) {J : Set Space}, IsCompact J →
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let g (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
    let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
    let α (j : ℕ) := List.replicate j ((0,1):SpaceTime × ℝ)
    let e (k : ℕ) : ℕ := if k=0 then 0 else 1
    ContDiffOn ℝ ∞ g S → ContDiffOn ℝ ∞ F Ω →
    (∀ y ∈ S, y.2 ∉ J → ∀ θ, F (y,θ) = 0) →
    (∀ y ∈ S, Function.Periodic (fun θ => F (y,θ)) period ∧ averageOf period (fun θ => F (y,θ)) = 0) →
    (∀ y ∈ Ω, U y = -phaseAcousticInverse (c y.1) (m y.1) (normalizedPrimitive period (fun θ => F (y.1,θ)) y.2)) →
    (∀ (t : Icc (0:ℝ) T) i, i ≤ b → SpatialGevreySup
      (fun x => orderedDerivativeWithin S (d i) g (t,x)) (H*μ^(e i)) D) →
    (∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j θ, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i)
      (fun z => orderedDerivativeWithin Ω (α j) (fun y => (F y).snd) (z,θ)) (t,x))
      ((A X*((B X)^j*(j.factorial:ℝ)^2))*μ^(1+e i)) (R X)) →
    ∀ (t : Icc (0:ℝ) T) i, i ≤ b → ∀ j (l : List (Fin 3)),
      let cost := μ^(1+e i)*(X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2)
      ProfileMixedBounds (profileMixedJet T (fun y => (F y).snd) t i j l) cost ∧
      ProfileMixedBounds (profileMixedJet T (fun y => (U y).fst) t i j l) cost := by
  let C := (2:ℝ)^b*(‖(lsmul ℝ ℝ (E := Space)).flip‖*H*max 1 (2*period))
  let G (x : ℝ) := C*A x
  let Q (x : ℝ) := 2*max D (R x)
  have pg : HasSeedScalePowerBound G := (HasSeedScalePowerBound.const C).mul pa
  have pq : HasSeedScalePowerBound Q := (HasSeedScalePowerBound.const 2).mul ((HasSeedScalePowerBound.const D).max pr)
  obtain ⟨s,sound⟩ := polynomial_mixed_bound_of_physical_slices (F := ℝ) pa pb pr
  obtain ⟨v,velocity⟩ := polynomial_mixed_bound_of_physical_slices (F := Space) pg pb pq
  refine ⟨max s v,?_⟩
  intro X hX hA hB hR T μ hT hμ hu c m F U J cJ S Ω g d α e sg sf off per form coeff rem t i hi j l cost
  have bb := zero_le_one.trans hB
  have mp : 0 ≤ max 1 (2*period) := zero_le_one.trans (le_max_left _ _)
  have cc : 0 ≤ C := by dsimp only [C]; positivity
  have q₀ := hD.trans (le_max_left D (R X))
  have su := (longitudinal_inverse_primitive_on_slab period_pos.le hT c m U F sg sf form).1
  let weight (n : ℕ) := (B X)^n*(n.factorial:ℝ)^2
  have w₀ (n : ℕ) : 0 ≤ weight n := by dsimp only [weight]; positivity
  have wm : weight (j-1) ≤ weight j := mul_le_mul (pow_le_pow_right₀ hB (Nat.sub_le j 1))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le j 1))) 2)
    (sq_nonneg _) (pow_nonneg bb _)
  have gU := velocity X hX (mul_nonneg cc hA) bb (mul_nonneg (by norm_num) q₀) hT (pow_nonneg hμ (1+e i))
    t i j (fun y => (U y).fst) su.fst (fun θ => by
      have bound := incoming_velocity_from_longitudinal_sound_mixed period_pos hT hH
        (mul_nonneg hA (w₀ j)) q₀ hμ hu cJ i j t θ m c U F sg sf off per form
        (fun k hk => spatialGevreySup_mono (by positivity) hD le_rfl (le_max_left _ _) (coeff t k (hk.trans hi)))
        (fun k hk β => spatialGevreyL2_mono (mul_nonneg (mul_nonneg hA (w₀ _)) (pow_nonneg hμ _)) hR
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wm hA) (pow_nonneg hμ _))
          (le_max_right _ _) (rem t k (hk.trans hi) (j-1) β))
      apply spatialGevreyL2_mono (by positivity) (by positivity) _ le_rfl bound
      calc
        _ ≤ ((2:ℝ)^b*(‖(lsmul ℝ ℝ (E := Space)).flip‖*H*(max 1 (2*period)*(A X*weight j))))*μ^(1+e i) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hμ _)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
        _ = _ := by dsimp only [G,C,weight]; ring) l
  have gF := sound X hX hA bb hR hT (pow_nonneg hμ _) t i j (fun y => (F y).snd) sf.snd (rem t i hi j) l
  have lift (n : ℕ) (hn : n ≤ max s v) :
      μ^(1+e i)*(X^(n*(l.length+j+1))*((l.length+j).factorial:ℝ)^2) ≤ cost := by
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hμ _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans hX) (Nat.mul_le_mul_right _ hn)) (sq_nonneg _)
  exact ⟨gF.mono (lift s (le_max_left _ _)),gU.mono (lift v (le_max_right _ _))⟩

end ChaplyginBlowup.Seed
