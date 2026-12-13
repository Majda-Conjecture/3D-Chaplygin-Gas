import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The trial parameter covers the old mean-inverse scale and the
actual fast shear. Finite-profile tails enter only through their small
bound after paying the frequency threshold. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_trialParameter_of_parent_and_leading_caps
    {P U z Y : ℝ} (hP : 2 ≤ P) (hU : 0 ≤ U) (hz : 1 ≤ z)
    (hParent : P ≤ Real.exp (U*z)) (hPay : Real.exp (276*(2*U+2)*z) ≤ Y) :
    let P₀ := 4*max (P^2) (Real.exp (U*z))
    2 ≤ P₀ ∧ P ≤ P₀ ∧ P^2 ≤ P₀ ∧ P₀^276 ≤ Y ∧
    ∀ {Jold Jfast tail : ℝ}, Jold ≤ P → Jfast ≤ Real.exp (U*z) → tail ≤ 1 →
      Jold+Jfast+tail+1 ≤ P₀ := by
  intro P₀
  let E := Real.exp (U*z)
  let M := max (P^2) E
  have hp : 1 ≤ P := one_le_two.trans hP
  have hps : P ≤ P^2 := by simpa only [pow_two] using le_mul_of_one_le_right (zero_le_one.trans hp) hp
  have hPM : P ≤ M := hps.trans (le_max_left _ _)
  have hM : 2 ≤ M := hP.trans hPM
  have hM₀ := zero_le_two.trans hM
  have hmP : M ≤ P₀ := le_mul_of_one_le_left hM₀ (by norm_num)
  have hE : E ≤ M := le_max_right _ _
  have hUz : 0 ≤ U*z := mul_nonneg hU (zero_le_one.trans hz)
  have hRise : U*z ≤ 2*(U*z) := by linarith only [hUz]
  have hMExp : M ≤ Real.exp (2*U*z) := by
    have eEq : Real.exp (U*z)^2 = Real.exp (2*U*z) := by
      rw [← Real.exp_nat_mul]
      push_cast
      congr 1
      ring
    exact max_le ((pow_le_pow_left₀ (zero_le_one.trans hp) hParent 2).trans_eq eEq)
      (Real.exp_le_exp.mpr (hRise.trans_eq (by ring)))
  have expOne : 2 ≤ Real.exp (1:ℝ) := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have hTwo : 2 ≤ Real.exp z := expOne.trans (Real.exp_le_exp.mpr hz)
  have hFour : 4 ≤ Real.exp (2*z) := by
    rw [two_mul,Real.exp_add]
    exact (by norm_num : (4:ℝ) ≤ 2*2).trans (mul_le_mul hTwo hTwo zero_le_two (Real.exp_nonneg _))
  have hPexp : P₀ ≤ Real.exp ((2*U+2)*z) := calc
    _ ≤ Real.exp (2*z)*Real.exp (2*U*z) :=
      mul_le_mul hFour hMExp hM₀ (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨hM.trans hmP,hPM.trans hmP,(le_max_left _ _).trans hmP,?_,?_⟩
  · refine (pow_le_pow_left₀ (zero_le_two.trans (hM.trans hmP)) hPexp 276).trans ?_
    rw [← Real.exp_nat_mul]
    have eq : (((276:ℕ):ℝ)*((2*U+2)*z)) = 276*(2*U+2)*z := by push_cast; ring
    rw [eq]
    exact hPay
  · intro Jold Jfast tail hOld hFast hTail
    change Jold+Jfast+tail+1 ≤ 4*M
    linarith only [hOld.trans hPM,hFast.trans hE,hTail,hM]

end ChaplyginBlowup.Acoustic
