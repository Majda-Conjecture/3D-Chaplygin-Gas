import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exact-background mean inverse and the subsequent Newton radius
use the same physical profile. The two polynomial radius requirements
are paid before the frequency is evaluated. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_mean_radius_budget
    {P Rprev Y : ℝ} (hP : 2 ≤ P) (hR : 1 ≤ Rprev)
    (prev : Rprev ≤ P^45) (pay : P^552 ≤ Y) :
    let Rmean := max Rprev (P^45)
    let P₀ := P^2
    P ≤ P₀ ∧ 2 ≤ P₀ ∧ 1 ≤ Rmean ∧ Rprev ≤ Rmean ∧ P^45 ≤ Rmean ∧
      Rprev ≤ P₀^39 ∧ Rmean ≤ P₀^39 ∧ P₀^276 ≤ Y := by
  intro Rmean P₀
  have hOne : 1 ≤ P := one_le_two.trans hP
  have hBase : P ≤ P₀ := by
    simpa only [P₀,pow_one] using pow_le_pow_right₀ hOne (show 1 ≤ (2:ℕ) by decide)
  have hMean : Rmean = P^45 := max_eq_right prev
  have hBound : P^45 ≤ P₀^39 := by
    change P^45 ≤ (P^2)^39
    rw [← pow_mul]
    exact pow_le_pow_right₀ hOne (by decide)
  have hPay : P₀^276 ≤ Y := by
    change (P^2)^276 ≤ Y
    rwa [← pow_mul]
  exact ⟨hBase,hP.trans hBase,hR.trans (le_max_left _ _),le_max_left _ _,le_max_right _ _,
    prev.trans hBound,hMean.le.trans hBound,hPay⟩

end ChaplyginBlowup.Acoustic
