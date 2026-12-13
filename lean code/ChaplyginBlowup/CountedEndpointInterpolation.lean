import ChaplyginBlowup.OpenAIGeometry.NonnegativeLogConvex

/-! The scalar part of the counted interpolation inequality in Section 3.
The quadratic exponent removes the constant in the local interpolation
inequality. We use OpenAI's finite log-convex sequence estimate on the
resulting normalized sequence. -/

noncomputable section

open Finset

namespace ChaplyginBlowup

private theorem le_one_of_logConvex_endpoints {N : ℕ} (x : ℕ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hLog : ∀ j, j+2 ≤ N → (x (j+1))^2 ≤ x j*x (j+2))
    (h0 : x 0 ≤ 1) (hN : x N ≤ 1) {i : ℕ} (hi : i ≤ N) : x i ≤ 1 := by
  let s := range (N+1)
  have hs : s.Nonempty := ⟨0,mem_range.mpr (Nat.zero_lt_succ N)⟩
  let M := s.sup' hs x
  have hM (j : ℕ) (hj : j ≤ N) : x j ≤ M := le_sup' x (mem_range.mpr (by omega))
  by_contra! hb
  have hM₁ : 1 < M := hb.trans_le (hM i hi)
  obtain ⟨j,hj,hJ⟩ := exists_mem_eq_sup' hs x
  change M = x j at hJ
  have hjN : j ≤ N := by
    have := mem_range.mp hj
    omega
  let a := 2*j-N
  have hAJ : a ≤ j := by omega
  have hRight : j+j-a ≤ N := by omega
  have hPair := EulerNonnegativeLogConvex.between N x hx hLog a j j hAJ le_rfl hRight
  have hSq : M*M ≤ M := by
    rw [← hJ] at hPair
    by_cases h : 2*j ≤ N
    · have hA : a = 0 := by omega
      rw [hA,Nat.sub_zero] at hPair
      exact hPair.trans ((mul_le_mul h0 (hM _ (by omega)) (hx _) zero_le_one).trans_eq
        (one_mul M))
    · have hB : j+j-a = N := by omega
      rw [hB] at hPair
      exact hPair.trans ((mul_le_mul (hM _ (hAJ.trans hjN)) hN (hx _) (zero_le_one.trans hM₁.le)).trans_eq
        (mul_one M))
  exact (not_lt_of_ge ((mul_le_iff_le_one_left (zero_lt_one.trans hM₁)).mp hSq)) hM₁

set_option maxHeartbeats 3500000 in
/-- An adjacent inequality with constant `K` costs exactly
`K^(j*(N-j)/2)` at the intermediate index. -/
theorem counted_interpolation_from_adjacent {N : ℕ} (hN : 0 < N) (A : ℕ → ℝ)
    (hA : ∀ j, 0 ≤ A j) {K U V : ℝ} (hK : 0 < K) (hU : 0 < U) (hV : 0 < V)
    (h0 : A 0 ≤ U) (hTop : A N ≤ V)
    (hMid : ∀ j, j+2 ≤ N → (A (j+1))^2 ≤ K*(A j*A (j+2)))
    {j : ℕ} (hj : j ≤ N) :
    A j ≤ K^((j:ℝ)*((N:ℝ)-j)/2)*U^(1-(j:ℝ)/N)*V^((j:ℝ)/N) := by
  let e (k : ℕ) : ℝ := (k:ℝ)*((N:ℝ)-k)/2
  let t (k : ℕ) : ℝ := (k:ℝ)/N
  let G (k : ℕ) := K^(e k)*U^(1-t k)*V^(t k)
  let X (k : ℕ) := A k/G k
  have hN' : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hG (k : ℕ) : 0 < G k := by dsimp only [G]; positivity
  have hG0 : G 0 = U := by simp [G,e,t]
  have hGN : G N = V := by simp [G,e,t,hN']
  have hGrec (k : ℕ) : K*(G k*G (k+2)) = (G (k+1))^2 := by
    have he : (1+e k+e (k+2)) = e (k+1)+e (k+1) := by
      dsimp only [e]
      push_cast
      ring
    have ht : t k+t (k+2) = t (k+1)+t (k+1) := by
      dsimp only [t]
      push_cast
      ring
    have ht' : (1-t k)+(1-t (k+2)) = (1-t (k+1))+(1-t (k+1)) := by linarith only [ht]
    calc
      _ = K^(1+e k+e (k+2))*U^((1-t k)+(1-t (k+2)))*V^(t k+t (k+2)) := by
        simp only [G,Real.rpow_add hK,Real.rpow_add hU,Real.rpow_add hV,Real.rpow_one]
        ring
      _ = _ := by
        rw [he,ht,ht']
        simp only [G,Real.rpow_add hK,Real.rpow_add hU,Real.rpow_add hV,pow_two]
        ring
  have hLog (k : ℕ) (hk : k+2 ≤ N) : (X (k+1))^2 ≤ X k*X (k+2) := by
    calc
      _ = (A (k+1))^2/(G (k+1))^2 := div_pow _ _ _
      _ ≤ (K*(A k*A (k+2)))/(G (k+1))^2 :=
        div_le_div_of_nonneg_right (hMid k hk) (sq_nonneg _)
      _ = _ := by
        rw [← hGrec]
        dsimp only [X]
        field_simp [hK.ne', (hG k).ne', (hG (k+2)).ne']
        <;> ring
  have hX0 : X 0 ≤ 1 := (div_le_one (hG 0)).mpr (by rwa [hG0])
  have hXN : X N ≤ 1 := (div_le_one (hG N)).mpr (by rwa [hGN])
  exact (div_le_one (hG j)).mp (le_one_of_logConvex_endpoints X
    (fun k => div_nonneg (hA k) (hG k).le) hLog hX0 hXN hj)

end ChaplyginBlowup
