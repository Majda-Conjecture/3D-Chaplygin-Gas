import ChaplyginBlowup.SymmetricSlabJetEnergy
import ChaplyginBlowup.SeedGevreyForcedEnergy

/-! A finite sum of differentiated Friedrichs energies on a closed slab. -/

noncomputable section

open Set Finset InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic Seed

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

/-- An estimate for a finite collection of jets with the same symmetric
generator and a norm bound on their actual combined remainders. -/
theorem regularised_finiteWord_normSum_le {ι : Type*} [Fintype ι] {T B : ℝ}
    (S : SymmetricSlabCoefficients T K) (n : ℕ) (hB : 0 ≤ B)
    (J R : ι → ℝ → L²) (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hD : ∀ a t, t ∈ Icc 0 T → HasDerivAt (J a)
      (S.regularised ⊤ n t (J a t) + spatialMollifier n (R a t)) t)
    (hR : ∀ t ∈ Icc 0 T, (∑ a, ‖R a t‖) ≤ B*(∑ a, ‖J a t‖)+g t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑ a, ‖J a t‖) ≤ ((∑ a, ‖J a 0‖) + ∫ s in 0..t, g s)*Real.exp ((S.energyGrowth+B)*t) := by
  let E (a : ι) (s : ℝ) := ‖J a s‖^2
  let d (a : ι) (s : ℝ) := 2*⟪J a s,S.regularised ⊤ n s (J a s) + spatialMollifier n (R a s)⟫
  have hEnergy (a : ι) (s : ℝ) (hs : s ∈ Icc 0 T) :=
    S.regularised_norm_sq_rate n hs (R a s) (hD a s hs)
  have h := weighted_sqrt_energy_le_forced (r := 1) (K := 0) zero_le_one le_rfl
    S.energyGrowth_nonneg hB g hg hg₀ (fun _ : ι => 0) E d (fun a s => ‖R a s‖)
    (fun _ _ _ => sq_nonneg _) (fun _ _ _ => norm_nonneg _)
    (fun a s hs => (hEnergy a s hs).1) (fun a s hs => (hEnergy a s hs).2)
  simp only [seedGevreyWeight,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,div_one,one_mul,
    E,Real.sqrt_sq_eq_abs,abs_norm,zero_mul,add_zero] at h
  exact h hR t ht

end ChaplyginBlowup.SymmetricSlabCoefficients
