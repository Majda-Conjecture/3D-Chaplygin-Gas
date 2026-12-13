import ChaplyginBlowup.SeedFrequencyForNewtonTrial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The seed frequency chosen before Mach also pays the first outer ray's
center error and the frequency-dependent comparison factor. -/

noncomputable section
open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

structure SeedFirstRayFrequencyMargin (q : ℕ) (L : ℝ) : Prop where
  center : ((q*2:ℕ):ℝ)+1 ≤ 3*L/4
  comparison : 528 ≤ L

/-- The selected frequency already pays for the ray margin. -/
theorem seedFirstRayFrequencyMargin_of_selection (Rm : ℝ) (q₀ p q kCyl k j : ℕ) :
    let cost := max (max (p:ℝ) (q*2+3:ℕ)) (max (max (kCyl:ℝ) k) (max (j:ℝ) 9034))
    let L : ℝ := (⌊max (10*(cost+q₀+100)) (1506/Rm)⌋₊:ℝ)+1
    SeedFirstRayFrequencyMargin q L := by
  intro cost L
  have qCost : ((q*2+3:ℕ):ℝ) ≤ cost := (le_max_right _ _).trans (le_max_left _ _)
  have radius : (9034:ℝ) ≤ cost := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have cut : max (10*(cost+q₀+100)) (1506/Rm) < L := Nat.lt_floor_add_one _
  have large := (le_max_left _ _).trans_lt cut
  have q0 := Nat.cast_nonneg (α := ℝ) q₀
  refine ⟨?_,by linarith only [radius,large,q0]⟩
  push_cast at qCost ⊢
  linarith only [qCost,radius,large,q0]

def SeedFirstRayCenterPayment (N q : ℕ) (X L C : ℝ) : Prop :=
  let freq := X^L
  C*(((Finset.Icc 2 N).card:ℝ)*(4*X^(q*2))+1)*freq⁻¹ ≤ freq^(-(1/4:ℝ))

theorem seedFirstRayCenterPayment_of_scale {N q : ℕ} {X L C : ℝ}
    (hL : SeedFirstRayFrequencyMargin q L) (hx : 1 ≤ X) (hC : 0 ≤ C)
    (large : C*(4*((Finset.Icc 2 N).card:ℝ)+1) ≤ X) :
    SeedFirstRayCenterPayment N q X L C := by
  unfold SeedFirstRayCenterPayment
  intro freq
  let n := ((Finset.Icc 2 N).card:ℝ)
  let r := q*2
  have Xp := zero_lt_one.trans_le hx
  have f0 : 0 < freq := Real.rpow_pos_of_pos Xp _
  have onePow : 1 ≤ X^r := one_le_pow₀ hx
  have main : C*(n*(4*X^r)+1) ≤ X^(r+1) := calc
    _ ≤ C*(n*(4*X^r)+X^r) := mul_le_mul_of_nonneg_left (add_le_add le_rfl onePow) hC
    _ = (C*(4*n+1))*X^r := by ring
    _ ≤ X*X^r := mul_le_mul_of_nonneg_right large (pow_nonneg Xp.le _)
    _ = _ := (pow_succ' X r).symm
  have power : X^(r+1) ≤ freq^(3/4:ℝ) := by
    rw [show freq^(3/4:ℝ) = X^(L*(3/4:ℝ)) from (Real.rpow_mul Xp.le _ _).symm,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx
    rw [Nat.cast_add, Nat.cast_one]
    exact hL.center.trans_eq (by ring)
  apply (mul_le_mul_of_nonneg_right (main.trans power) (inv_nonneg.mpr f0.le)).trans_eq
  rw [← Real.rpow_neg_one,← Real.rpow_add f0]
  norm_num

theorem eventually_seedFirstRayCenterPayment {D L C : ℝ} {N q : ℕ}
    (hD : 0 < D) (hL : SeedFirstRayFrequencyMargin q L) (hC : 0 ≤ C) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, SeedFirstRayCenterPayment N q (μ^(-1/D)) L C := by
  have grow := tendsto_rpow_neg_nhdsGT_zero
    (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  filter_upwards [grow.eventually (eventually_ge_atTop (1:ℝ)),
    grow.eventually (eventually_ge_atTop (C*(4*((Finset.Icc 2 N).card:ℝ)+1)))] with μ hX hLarge
  exact seedFirstRayCenterPayment_of_scale hL hX hC hLarge

end ChaplyginBlowup.Seed
