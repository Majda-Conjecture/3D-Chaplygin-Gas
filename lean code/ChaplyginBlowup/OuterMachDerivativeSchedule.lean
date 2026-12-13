import ChaplyginBlowup.OuterDerivativeSchedule
import ChaplyginBlowup.OuterPhysicalLifespan

/-! Fix the largest admissible derivative order of each physical layer
before asking the finite-profile construction for that layer. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup

def outerManuscriptDerivativeOrder (z : ℝ) (q₀ : ℕ) (L : ℕ → ℝ) (n : ℕ) : ℕ := by
  classical
  let cap := Real.sqrt (Real.sqrt (outerFastScale z n))
  exact Nat.findGreatest (fun q : ℕ => q₀ ≤ q ∧ L q ≤ cap) ⌊cap⌋₊

theorem outerManuscriptDerivativeOrder_spec {z : ℝ} (hz : 2 ≤ z)
    (q₀ : ℕ) (L : ℕ → ℝ) (hL : ∀ q : ℕ, (q:ℝ) ≤ L q)
    (hStart : L q₀ ≤ Real.sqrt (Real.sqrt z)) :
    let q := outerManuscriptDerivativeOrder z q₀ L
    Monotone q ∧ Tendsto q atTop atTop ∧ ∀ n,
      let cap := Real.sqrt (Real.sqrt (outerFastScale z n))
      q₀ ≤ q n ∧ L (q n) ≤ cap ∧ ∀ r, q₀ ≤ r → L r ≤ cap → r ≤ q n := by
  classical
  obtain ⟨orders,hMono,hLimit,hGreatest⟩ := exists_outerDerivativeSchedule hz q₀ L hL hStart
  have hEq : orders = outerManuscriptDerivativeOrder z q₀ L := by
    funext n
    let cap := Real.sqrt (Real.sqrt (outerFastScale z n))
    let P (k : ℕ) := q₀ ≤ k ∧ L k ≤ cap
    have ok : P (orders n) := ⟨(hGreatest n).1,(hGreatest n).2.1⟩
    have within : orders n ≤ ⌊cap⌋₊ := Nat.le_floor ((hL _).trans ok.2)
    change orders n = Nat.findGreatest P ⌊cap⌋₊
    have hFound : P (Nat.findGreatest P ⌊cap⌋₊) := Nat.findGreatest_spec within ok
    exact le_antisymm (Nat.le_findGreatest within ok) ((hGreatest n).2.2 _ hFound.1 hFound.2)
  exact hEq ▸ ⟨hMono,hLimit,hGreatest⟩

theorem eventually_outerManuscriptDerivativeOrder {D : ℝ} (hD : 0 < D) (q₀ : ℕ)
    (L : ℕ → ℝ) (hL : ∀ q : ℕ, (q:ℝ) ≤ L q) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      let q := outerManuscriptDerivativeOrder z q₀ L
      Monotone q ∧ Tendsto q atTop atTop ∧ ∀ n,
        let cap := Real.sqrt (Real.sqrt (outerFastScale z n))
        q₀ ≤ q n ∧ L (q n) ≤ cap ∧ ∀ r, q₀ ≤ r → L r ≤ cap → r ≤ q n := by
  have hX := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have hZ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hX
  have hCap := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hZ)
  filter_upwards [hZ.eventually (eventually_ge_atTop 2),hCap.eventually (eventually_ge_atTop (L q₀))]
    with μ hz hStart
  exact outerManuscriptDerivativeOrder_spec hz q₀ L hL hStart

end ChaplyginBlowup
