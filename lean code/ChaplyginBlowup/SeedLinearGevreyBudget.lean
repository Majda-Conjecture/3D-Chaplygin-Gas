import ChaplyginBlowup.GevreyEnergyWeights
import ChaplyginBlowup.SymmetricSlabGevreyWordNorm

/-! The derivative bounds for the principal and lower multipliers of
the seed equations give radius bounds independent of the truncation.
The principal term omits order zero. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

private theorem coordinateWordSum_le_factorial {M R : ℝ} (m : ℕ)
    (C : List (Fin 3) → ℝ)
    (h : ∀ l, l.length = m → C l ≤ M*R^m*(m.factorial:ℝ)^2) :
    coordinateWordSum C m ≤ M*(3*R)^m*(m.factorial:ℝ)^2 := by
  unfold coordinateWordSum
  calc
    _ ≤ ∑ _w : Fin m → Fin 3, M*R^m*(m.factorial:ℝ)^2 :=
      sum_le_sum fun w _ => h (List.ofFn w) List.length_ofFn
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
      ring

private theorem half_geometric_partial (N : ℕ) :
    (∑ m ∈ range N, (1/2:ℝ)^m) ≤ 2 := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  calc
    _ ≤ ∑' m : ℕ, (1/2:ℝ)^m := h.sum_le_tsum _ (fun m _ => by positivity)
    _ = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ)<1)]
      norm_num

private theorem weight_mul_factorial (r M R : ℝ) (m : ℕ) :
    seedGevreyWeight r m*(M*(3*R)^m*(m.factorial:ℝ)^2) = M*(r*(3*R))^m := by
  rw [seedGevreyWeight,mul_pow]
  have hn : (m.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Sum the actual coordinate-word coefficient bounds in the norms used
by the truncated, shrinking-radius Gevrey energy inequality. -/
theorem seedLinearGevreyBudget_of_jetBounds {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrR : r*(3*R) ≤ 1/2) (N : ℕ)
    (a : Fin 3 → ℝ) (b : ℝ) (ha : ∀ i, 0 ≤ a i) (hb : 0 ≤ b)
    (A : Fin 3 → List (Fin 3) → ℝ) (B : List (Fin 3) → ℝ)
    (hA : ∀ i l, l ≠ [] → A i l ≤ a i*R^l.length*(l.length.factorial:ℝ)^2)
    (hB : ∀ l, B l ≤ b*R^l.length*(l.length.factorial:ℝ)^2) :
    (∑ i : Fin 3, r⁻¹ * (∑ m ∈ range (N+1), seedGevreyWeight r m *
      (if m = 0 then 0 else coordinateWordSum (A i) m))) ≤ (6*R)*(∑ i, a i) ∧
    (∑ m ∈ range (N+1), seedGevreyWeight r m*coordinateWordSum B m) ≤ 2*b := by
  let s := r*(3*R)
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hPow (m : ℕ) : s^m ≤ (1/2:ℝ)^m := pow_le_pow_left₀ hs hrR m
  have hWeight (m : ℕ) : 0 ≤ seedGevreyWeight r m := by unfold seedGevreyWeight; positivity
  have hAr (i : Fin 3) (m : ℕ) :
      r⁻¹*(seedGevreyWeight r (m+1)*coordinateWordSum (A i) (m+1)) ≤
        ((3*R)*a i)*(1/2:ℝ)^m := by
    have hWord := coordinateWordSum_le_factorial (m+1) (A i) (fun l hl => by
      have hn : l ≠ [] := by intro h; simp [h] at hl
      simpa only [hl] using hA i l hn)
    calc
      _ ≤ r⁻¹*(seedGevreyWeight r (m+1)*(a i*(3*R)^(m+1)*((m+1).factorial:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWord (hWeight _)) (inv_nonneg.mpr hr.le)
      _ = ((3*R)*a i)*s^m := by
        rw [weight_mul_factorial,pow_succ]
        change r⁻¹*(a i*(s^m*(r*(3*R)))) = _
        field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPow m) (mul_nonneg (by positivity) (ha i))
  have hAsum (i : Fin 3) :
      r⁻¹*(∑ m ∈ range (N+1), seedGevreyWeight r m *
        (if m = 0 then 0 else coordinateWordSum (A i) m)) ≤ (6*R)*a i := by
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero,if_false,if_true,mul_zero,add_zero]
    rw [mul_sum]
    calc
      _ ≤ ∑ m ∈ range N, ((3*R)*a i)*(1/2:ℝ)^m := sum_le_sum fun m _ => hAr i m
      _ = ((3*R)*a i)*(∑ m ∈ range N, (1/2:ℝ)^m) := (mul_sum ..).symm
      _ ≤ ((3*R)*a i)*2 :=
        mul_le_mul_of_nonneg_left (half_geometric_partial N) (mul_nonneg (by positivity) (ha i))
      _ = _ := by ring
  refine ⟨(sum_le_sum fun i (_ : i ∈ Finset.univ) => hAsum i).trans_eq (by rw [mul_sum]),?_⟩
  have hBr (m : ℕ) : seedGevreyWeight r m*coordinateWordSum B m ≤ b*(1/2:ℝ)^m := calc
    _ ≤ seedGevreyWeight r m*(b*(3*R)^m*(m.factorial:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (coordinateWordSum_le_factorial m B (fun l hl => by
        simpa only [hl] using hB l)) (hWeight m)
    _ = b*s^m := weight_mul_factorial r b R m
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPow m) hb
  calc
    _ ≤ ∑ m ∈ range (N+1), b*(1/2:ℝ)^m := sum_le_sum fun m _ => hBr m
    _ = b*(∑ m ∈ range (N+1), (1/2:ℝ)^m) := (mul_sum ..).symm
    _ ≤ b*2 := mul_le_mul_of_nonneg_left (half_geometric_partial (N+1)) hb
    _ = _ := mul_comm _ _

end ChaplyginBlowup.Seed
