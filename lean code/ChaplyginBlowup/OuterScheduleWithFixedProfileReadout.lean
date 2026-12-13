import ChaplyginBlowup.DerivativeWeight
import ChaplyginBlowup.FirstAndPositivePacketOrderAtMach
import ChaplyginBlowup.OuterManuscriptPacketOrder

/-! Fixed readout of the all-order profile estimate, and its cost at the
actual orders of one Mach schedule (supplement, Sections 5 and 6.5). -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

/-- The logarithm of the factorial and of the finite composition cost occurs
once, outside the Gevrey exponent. Here `k` already includes the derivative
shift required at the order being read. -/
def fixedProfileReadoutExponent (k : ℕ) (level operations : ℝ) : ℝ :=
  level * (1 + (k : ℝ) + (k : ℝ) ^ 16) +
    2 * Real.log (k.factorial : ℝ) + Real.log (max 1 operations)

/-- Read the all-order bound at any word length up to the fixed shifted
order. This uses the factorial in the manuscript's finite exponent and
allows a different bound for the radius and the Gevrey parameter. -/
theorem fixed_profile_weight_readout {m k : ℕ} {level Ξ A radius : ℝ}
    (hm : m ≤ k) (hLevel : 0 ≤ level) (hΞ : 1 ≤ Ξ)
    (hr : 0 ≤ radius) (hRadius : radius ≤ Real.exp (level * Ξ))
    (hA : A ≤ level * Ξ) (operations : ℝ) :
    max 1 operations * Real.exp (level * Ξ) * DerivativeWeight.weight m A radius ≤
      Real.exp (fixedProfileReadoutExponent k level operations * Ξ) := by
  let U := level * Ξ
  let F : ℝ := k.factorial
  let B := max 1 operations
  have hU : 0 ≤ U := mul_nonneg hLevel (zero_le_one.trans hΞ)
  have hF : 1 ≤ F := by
    change (1 : ℝ) ≤ (k.factorial : ℝ)
    exact_mod_cast (show 1 ≤ k.factorial from Nat.factorial_pos k)
  have hB : 1 ≤ B := le_max_left _ _
  have order : (m : ℝ) ≤ k := Nat.cast_le.mpr hm
  have radialPower : radius ^ m ≤ Real.exp ((k : ℝ) * U) :=
    ((pow_le_pow_left₀ hr hRadius m).trans_eq (Real.exp_nat_mul U m).symm).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right order hU))
  have factorialPower : (m.factorial : ℝ) ^ 2 ≤ F ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.factorial_le hm)) 2
  have exponent : Real.exp (A * (m : ℝ) ^ 16) ≤ Real.exp (U * (k : ℝ) ^ 16) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hA (pow_nonneg (Nat.cast_nonneg _) 16)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) order 16) hU))
  have weight := mul_le_mul
    (mul_le_mul radialPower factorialPower (sq_nonneg _) (Real.exp_nonneg _)) exponent
    (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (sq_nonneg F))
  have factorialExp : F ^ 2 = Real.exp (2 * Real.log F) := by
    simpa only [Nat.cast_ofNat, Real.exp_log (zero_lt_one.trans_le hF)] using
      (Real.exp_nat_mul (Real.log F) 2).symm
  have logCost : 0 ≤ 2 * Real.log F + Real.log B :=
    add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hF)) (Real.log_nonneg hB)
  calc
    _ ≤ B * Real.exp U *
        (Real.exp ((k : ℝ) * U) * F ^ 2 * Real.exp (U * (k : ℝ) ^ 16)) :=
      mul_le_mul_of_nonneg_left weight (mul_nonneg (zero_le_one.trans hB) (Real.exp_nonneg _))
    _ = Real.exp (Real.log B) * Real.exp U *
        (Real.exp ((k : ℝ) * U) * Real.exp (2 * Real.log F) * Real.exp (U * (k : ℝ) ^ 16)) := by
      rw [Real.exp_log (zero_lt_one.trans_le hB), ← factorialExp]
    _ = Real.exp (level * (1 + (k : ℝ) + (k : ℝ) ^ 16) * Ξ +
        (2 * Real.log F + Real.log B)) := by
      simp only [← Real.exp_add]
      congr 1
      dsimp only [U]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (calc
      _ ≤ level * (1 + (k : ℝ) + (k : ℝ) ^ 16) * Ξ + (2 * Real.log F + Real.log B) * Ξ :=
        add_le_add le_rfl (le_mul_of_one_le_right logCost hΞ)
      _ = fixedProfileReadoutExponent k level operations * Ξ := by
        dsimp only [fixedProfileReadoutExponent, F, B]
        ring)

/-- Evaluate the fixed-order exponent at `r(q)` and `N(q)`. The order
inside that exponent includes the shift of the profile computation itself
(supplement, lines 4136–4141 and 5787–5799). -/
def outerProfileFormExponent (readout truncation : ℕ) (shift level operations : ℝ) : ℝ :=
  max 1 (max level (fixedProfileReadoutExponent
    (outerPacketProfileReadoutOrder 0 readout truncation shift) level operations))

/-- Choose the packet budget after the actual truncation, the profile
exponent and the finite operations have been supplied, and before Mach.
The first packet and all adjacent positive packets use the same schedule.
At each selected order this budget pays the all-order weight at every
fixed profile word length used there. -/
theorem exists_common_schedule_with_fixed_profile_readout
    {D initial shift : ℝ} (hD : 0 < D) (hShift : 0 ≤ shift) (q₀ : ℕ)
    (base N : ℕ → ℕ) (C level : ℕ → ℝ) (packet stage operations : ℕ → ℕ → ℝ)
    (hC : ∀ p, 0 ≤ C p) (hLevel : ∀ n, 0 ≤ level n)
    {First : ℕ → ℝ → Prop} {Next : ℕ → ℕ → ℝ → Prop}
    (first : ∀ p, q₀ ≤ p → ∀ᶠ μ : ℝ in 𝓝[>] 0, First p μ)
    (next : ∀ q p, q₀ ≤ p → p ≤ q → ∀ᶠ v : ℝ in atTop, Next p q v) :
    let r := fun p => outerPacketProfileReadoutOrder (base p) p (N p) shift
    let form := fun p => outerProfileFormExponent (r p) (N p) shift (level (N p))
      (operations (r p) (N p))
    ∃ Lpkt : ℕ → ℝ, (∀ p, max 1 (packet (N p) p) ≤ Lpkt p) ∧
      let L := outerManuscriptFiniteOrderCost q₀ C Lpkt form r
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let z := (μ ^ (-1 / D)) ^ (1 / 4 : ℝ)
        let q := outerManuscriptDerivativeOrder z q₀ L
        initial ≤ z ∧ Monotone q ∧ Tendsto q atTop atTop ∧ First (q 0) μ ∧
          ∀ j, let p := q j
            Next p (q (j + 1)) (outerFastScale z j) ∧
            base p ≤ r p ∧ (p : ℝ) + shift * ((N p : ℝ) + 1) ≤ (r p : ℝ) ∧
            stage p (N p) ≤ L p ∧ (1 + form p) * ((r p : ℝ) + 1) ^ 16 ≤ L p ∧
            L p ≤ Real.sqrt (Real.sqrt (outerFastScale z j)) ∧
            ∀ m ≤ outerPacketProfileReadoutOrder 0 (r p) (N p) shift,
              ∀ (Ξ A radius : ℝ), 1 ≤ Ξ → 0 ≤ radius →
              radius ≤ Real.exp (level (N p) * Ξ) → A ≤ level (N p) * Ξ →
              max 1 (operations (r p) (N p)) * Real.exp (level (N p) * Ξ) *
                DerivativeWeight.weight m A radius ≤ Real.exp (L p * Ξ) := by
  intro r form
  have formOne (p : ℕ) : 1 ≤ form p := le_max_left _ _
  obtain ⟨Lpkt, cover, above, paid, admitted⟩ :=
    exists_common_order_schedule_for_first_and_positive_packets (initial := initial)
      hD q₀ C (fun p => packet (N p) p) form r N (fun p => level (N p))
      (fun p n _ => stage p n) hC (fun p => zero_le_one.trans (formOne p)) first next
  refine ⟨Lpkt, cover, ?_⟩
  intro L
  filter_upwards [admitted] with μ atMach
  intro z q
  obtain ⟨hi, hz, start, _, _, _, firstAtMach, nextAtMach⟩ := atMach
  obtain ⟨mono, grows, chosen⟩ := outerManuscriptDerivativeOrder_spec hz q₀ L above start
  refine ⟨hi, mono, grows, firstAtMach, ?_⟩
  intro j p
  obtain ⟨eligible, cap, _⟩ := chosen j
  have readout := outerPacketProfileReadoutOrder_spec (base p) p (N p) hShift
  let price := (1 + form p) * ((r p : ℝ) + 1) ^ 16
  have packetNonneg : 0 ≤ Lpkt p := zero_le_one.trans ((le_max_left _ _).trans (cover p))
  have newtonNonneg : 0 ≤ 16 * (1 + C p) :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (hC p))
  have pricePaid : price ≤ L p := calc
    price ≤ (p : ℝ) + 16 * (1 + C p) + Lpkt p + price :=
      le_add_of_nonneg_left (add_nonneg (add_nonneg (Nat.cast_nonneg _) newtonNonneg) packetNonneg)
    _ ≤ (p : ℝ) + 16 * (1 + C p) + Lpkt p + price + (r p : ℝ) :=
      le_add_of_nonneg_right (Nat.cast_nonneg _)
    _ ≤ L p := le_outerManuscriptFiniteOrderCost q₀ C Lpkt form r eligible (le_max_right q₀ p)
  refine ⟨nextAtMach j, readout.1, readout.2.2, paid p eligible, pricePaid, cap, ?_⟩
  intro m hm Ξ A radius hΞ hr hRadius hA
  have large : form p ≤ price :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (add_nonneg zero_le_one (zero_le_one.trans (formOne p)))
        (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg (r p)))))
  have fixedPaid : fixedProfileReadoutExponent
      (outerPacketProfileReadoutOrder 0 (r p) (N p) shift)
      (level (N p)) (operations (r p) (N p)) ≤ L p :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (large.trans pricePaid))
  exact (fixed_profile_weight_readout hm (hLevel _) hΞ hr hRadius hA _).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right fixedPaid (zero_le_one.trans hΞ)))

end ChaplyginBlowup.Seed
