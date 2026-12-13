import ChaplyginBlowup.WeightedInverseOrderBudget

/-! The fixed low orders of the weighted inverse use bounded
coefficient derivatives. Finite induction gives a single power of
the physical low-order control. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem weightedInverse_baseOrderBudget {b a : ℕ} {P : ℝ} (hP : 2 ≤ P)
    (U F : ℕ → ℝ) (hF : 0 ≤ F b) (hMono : Monotone F)
    (h₀ : U 0 ≤ P^a*F 0)
    (hStep : ∀ j < b, U (j+1) ≤ P^a*(U j+F (j+1))) :
    U b ≤ P^(a+(a+1)*b)*F b := by
  let K (j : ℕ) := P^(a+(a+1)*j)
  have hP₁ : 1 ≤ P := by linarith only [hP]
  have hP₀ := zero_le_one.trans hP₁
  have hK (j : ℕ) : 1 ≤ K j := one_le_pow₀ hP₁
  have hPow (j : ℕ) : K (j+1) = P^a*P*K j := by
    dsimp only [K]
    rw [← pow_succ,← pow_add]
    congr 1 <;> ring
  have h (j : ℕ) (hj : j ≤ b) : U j ≤ K j*F b := by
    induction j with
    | zero =>
      have hb : F 0 ≤ F b := hMono (Nat.zero_le b)
      simpa only [K,mul_zero,add_zero] using h₀.trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hP₀ _))
    | succ j ih =>
      have hlt : j < b := hj
      calc
        _ ≤ P^a*(U j+F (j+1)) := hStep j hlt
        _ ≤ P^a*(K j*F b+F b) :=
          mul_le_mul_of_nonneg_left (add_le_add (ih hlt.le) (hMono hj)) (pow_nonneg hP₀ _)
        _ ≤ P^a*((2:ℝ)*(K j*F b)) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hP₀ _)
          rw [two_mul]
          exact add_le_add le_rfl (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hK j) hF)
        _ ≤ P^a*(P*(K j*F b)) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hP₀ _)
          exact mul_le_mul_of_nonneg_right hP (mul_nonneg (zero_le_one.trans (hK j)) hF)
        _ = K (j+1)*F b := by rw [hPow]; ring
  exact h b le_rfl

end ChaplyginBlowup.Acoustic
