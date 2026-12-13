import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity

/-! The integer cutoff and the fixed derivative shifts in the outer
order schedule are determined before the frequency is chosen. -/

noncomputable section

namespace ChaplyginBlowup.Seed

/-- The cutoff N(q) from eq:packet-order-choice. -/
def outerPacketTruncationOrder (Cnewton Dloss : ℝ) (q : ℕ) : ℕ :=
  max 6 (max ⌈Cnewton⌉₊ (⌈Dloss⌉₊+q+20))

theorem outerPacketTruncationOrder_spec {Cnewton Dloss : ℝ} {q N : ℕ}
    (cutoff : outerPacketTruncationOrder Cnewton Dloss q ≤ N) :
    6 ≤ N ∧ Cnewton ≤ (N:ℝ) ∧ Dloss+(q:ℝ)+20 ≤ (N:ℝ) := by
  have enoughNewton : ⌈Cnewton⌉₊ ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans cutoff)
  have enoughLoss : ⌈Dloss⌉₊+q+20 ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans cutoff)
  refine ⟨(le_max_left _ _).trans cutoff,(Nat.le_ceil Cnewton).trans (Nat.cast_le.mpr enoughNewton),?_⟩
  have loss : Dloss+(q:ℝ)+20 ≤ ((⌈Dloss⌉₊+q+20:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
    exact add_le_add (add_le_add (Nat.le_ceil Dloss) (le_refl (q:ℝ))) (le_refl (20:ℝ))
  exact loss.trans (Nat.cast_le.mpr enoughLoss)

/-- The integer r(q) includes the base order and every finite shift
q+C₀(N+1) required by the completed profile. -/
def outerPacketProfileReadoutOrder (b q N : ℕ) (C₀ : ℝ) : ℕ :=
  max b ⌈(q:ℝ)+C₀*((N:ℝ)+1)⌉₊

theorem outerPacketProfileReadoutOrder_spec (b q N : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    let r := outerPacketProfileReadoutOrder b q N C₀
    b ≤ r ∧ q ≤ r ∧ (q:ℝ)+C₀*((N:ℝ)+1) ≤ (r:ℝ) := by
  intro r
  have bound : (q:ℝ)+C₀*((N:ℝ)+1) ≤ (r:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have low : (q:ℝ) ≤ (q:ℝ)+C₀*((N:ℝ)+1) :=
    le_add_of_nonneg_right (mul_nonneg hC₀ (by positivity))
  exact ⟨le_max_left _ _,Nat.cast_le.mp (low.trans bound),bound⟩

end ChaplyginBlowup.Seed
