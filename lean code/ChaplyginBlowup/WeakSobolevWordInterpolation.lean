import ChaplyginBlowup.SpatialDifferenceDerivative
import ChaplyginBlowup.OpenAIGeometry.NonnegativeLogConvex

/-! Ordinary derivative-word interpolation on the physical weak Sobolev
fields. The largest word norm is log-convex by weak integration by parts.
The scalar sequence estimate is from OpenAI's Euler formalization. -/

noncomputable section

open Finset MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

def spatialWordMaximum (u : List Space → HilbertSpatialL2 K) (n : ℕ) : ℝ :=
  (univ : Finset (Fin n → Fin 3)).sup' univ_nonempty (fun w => ‖u ((List.ofFn w).map axis)‖)

theorem norm_weakWord_le_maximum (u : List Space → HilbertSpatialL2 K)
    {n : ℕ} (w : Fin n → Fin 3) :
    ‖u ((List.ofFn w).map axis)‖ ≤ spatialWordMaximum u n :=
  le_sup' (fun v => ‖u ((List.ofFn v).map axis)‖) (mem_univ w)

theorem spatialWordMaximum_nonneg (u : List Space → HilbertSpatialL2 K) (n : ℕ) :
    0 ≤ spatialWordMaximum u n :=
  (norm_nonneg _).trans (norm_weakWord_le_maximum u (fun _ : Fin n => 0))

theorem spatialWordMaximum_logConvex (u : List Space → HilbertSpatialL2 K) (n : ℕ)
    (hu : ∀ l : List Space, l.length ≤ n+1 → ∀ d, IsSpatialWeakDerivative d (u l) (u (d::l))) :
    (spatialWordMaximum u (n+1))^2 ≤ spatialWordMaximum u n*spatialWordMaximum u (n+2) := by
  obtain ⟨w,_,hw⟩ := exists_mem_eq_sup' (univ_nonempty :
    (univ : Finset (Fin (n+1) → Fin 3)).Nonempty)
    (fun w => ‖u ((List.ofFn w).map axis)‖)
  change spatialWordMaximum u (n+1) = ‖u ((List.ofFn w).map axis)‖ at hw
  let d := axis (w 0)
  let l := (List.ofFn (Fin.tail w)).map axis
  have hFirst : (List.ofFn w).map axis = d::l := by
    rw [List.ofFn_succ] <;> rfl
  have hNext : (List.ofFn (Fin.cons (w 0) w)).map axis = d::d::l := by
    rw [List.ofFn_succ,List.map_cons,Fin.cons_zero]
    change d::(List.ofFn w).map axis = _
    rw [hFirst]
  have hLength : l.length = n := by simp [l]
  have h := (hu l (by omega) d).inner_parts
    (hu (d::l) (by simp [hLength]) d)
  rw [real_inner_self_eq_norm_sq] at h
  rw [hw,hFirst]
  calc
    _ = -⟪u l,u (d::d::l)⟫_ℝ := h
    _ ≤ |⟪u l,u (d::d::l)⟫_ℝ| := neg_le_abs _
    _ ≤ ‖u l‖*‖u (d::d::l)‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul (norm_weakWord_le_maximum u (Fin.tail w))
      (hNext ▸ norm_weakWord_le_maximum u (Fin.cons (w 0) w)) (norm_nonneg _)
      (spatialWordMaximum_nonneg u n)

private theorem div_word_logConvex (a : ℕ → ℝ) (k : ℕ)
    (h : (a (k+1))^2 ≤ a k*a (k+2)) {C : ℝ} (hC : 0 ≤ C) :
    (a (k+1)/C)^2 ≤ (a k/C)*(a (k+2)/C) := by
  rw [div_pow,div_mul_div_comm,pow_two C]
  exact div_le_div_of_nonneg_right h (mul_nonneg hC hC)

private theorem max_word_logConvex (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (k : ℕ) (hA : (a (k+1))^2 ≤ a k*a (k+2)) (hB : (b (k+1))^2 ≤ b k*b (k+2)) :
    (max (a (k+1)) (b (k+1)))^2 ≤ max (a k) (b k)*max (a (k+2)) (b (k+2)) := by
  rcases le_total (a (k+1)) (b (k+1)) with he | he
  · rw [max_eq_right he]
    exact hB.trans (mul_le_mul (le_max_right ..) (le_max_right ..)
      (hb _) ((ha _).trans (le_max_left ..)))
  · rw [max_eq_left he]
    exact hA.trans (mul_le_mul (le_max_left ..) (le_max_left ..)
      (ha _) ((ha _).trans (le_max_left ..)))

set_option maxHeartbeats 6600000 in
/-- Two genuine derivative words share only one copy of a high norm. -/
theorem spatialWordMaximum_tame_product
    (u : List Space → HilbertSpatialL2 K) (v : List Space → HilbertSpatialL2 L)
    {b m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hij : i+j ≤ m+b)
    (hu : ∀ l : List Space, l.length < m → ∀ d, IsSpatialWeakDerivative d (u l) (u (d::l)))
    (hv : ∀ l : List Space, l.length < m → ∀ d, IsSpatialWeakDerivative d (v l) (v (d::l)))
    {U₀ V₀ U₁ V₁ : ℝ} (hU₀ : 0 < U₀) (hV₀ : 0 < V₀)
    (hU : ∀ r ≤ b, spatialWordMaximum u r ≤ U₀)
    (hV : ∀ r ≤ b, spatialWordMaximum v r ≤ V₀)
    (hUh : ∀ r ≤ m, spatialWordMaximum u r ≤ U₁)
    (hVh : ∀ r ≤ m, spatialWordMaximum v r ≤ V₁) :
    spatialWordMaximum u i*spatialWordMaximum v j ≤ max (U₁*V₀) (U₀*V₁) := by
  let A (r : ℕ) := spatialWordMaximum u r/U₀
  let B (r : ℕ) := spatialWordMaximum v r/V₀
  let X (r : ℕ) := max (A r) (B r)
  let C := max (U₁/U₀) (V₁/V₀)
  have hA₀ (r : ℕ) : 0 ≤ A r := div_nonneg (spatialWordMaximum_nonneg u r) hU₀.le
  have hB₀ (r : ℕ) : 0 ≤ B r := div_nonneg (spatialWordMaximum_nonneg v r) hV₀.le
  have hX₀ (r : ℕ) : 0 ≤ X r := (hA₀ r).trans (le_max_left ..)
  have hLog (r : ℕ) (hr : r+2 ≤ m) : (X (r+1))^2 ≤ X r*X (r+2) :=
    max_word_logConvex A B hA₀ hB₀ r
      (div_word_logConvex _ r (spatialWordMaximum_logConvex u r
        (fun l hl => hu l (by omega))) hU₀.le)
      (div_word_logConvex _ r (spatialWordMaximum_logConvex v r
        (fun l hl => hv l (by omega))) hV₀.le)
  have hLow (r : ℕ) (hr : r ≤ b) : X r ≤ 1 :=
    max_le ((div_le_one hU₀).2 (hU r hr)) ((div_le_one hV₀).2 (hV r hr))
  have hHigh (r : ℕ) (hr : r ≤ m) : X r ≤ C :=
    max_le ((div_le_div_of_nonneg_right (hUh r hr) hU₀.le).trans (le_max_left ..))
      ((div_le_div_of_nonneg_right (hVh r hr) hV₀.le).trans (le_max_right ..))
  have hProd' (i j : ℕ) (hj : j ≤ m) (hsum : i+j ≤ m+b) (hij : i ≤ j) : X i*X j ≤ C := by
    by_cases h : i ≤ b
    · exact (mul_le_mul (hLow i h) (hHigh j hj) (hX₀ _) zero_le_one).trans_eq (one_mul C)
    have hb' : b ≤ i := by omega
    have hEnd := EulerNonnegativeLogConvex.between m X hX₀ hLog b i j hb' hij (by omega)
    exact hEnd.trans ((mul_le_mul (hLow b le_rfl) (hHigh (i+j-b) (by omega)) (hX₀ _)
      zero_le_one).trans_eq (one_mul C))
  have hProd : X i*X j ≤ C := by
    rcases le_total i j with h | h
    · exact hProd' i j hj hij h
    · rw [mul_comm]
      exact hProd' j i hi (by omega) h
  have hUi : spatialWordMaximum u i ≤ U₀*X i :=
    ((div_le_iff₀ hU₀).1 (show A i ≤ X i from le_max_left ..)).trans_eq (mul_comm ..)
  have hVj : spatialWordMaximum v j ≤ V₀*X j :=
    ((div_le_iff₀ hV₀).1 (show B j ≤ X j from le_max_right ..)).trans_eq (mul_comm ..)
  calc
    _ ≤ (U₀*X i)*(V₀*X j) :=
      mul_le_mul hUi hVj (spatialWordMaximum_nonneg v j) (mul_nonneg hU₀.le (hX₀ i))
    _ = (U₀*V₀)*(X i*X j) := by ring
    _ ≤ (U₀*V₀)*C := mul_le_mul_of_nonneg_left hProd (mul_nonneg hU₀.le hV₀.le)
    _ ≤ _ := by
      rcases le_total (U₁/U₀) (V₁/V₀) with h | h
      · rw [show C = V₁/V₀ from max_eq_right h,
          show U₀*V₀*(V₁/V₀) = U₀*V₁ by field_simp [hV₀.ne']]
        exact le_max_right ..
      · rw [show C = U₁/U₀ from max_eq_left h,
          show U₀*V₀*(U₁/U₀) = U₁*V₀ by field_simp [hU₀.ne'] <;> ring]
        exact le_max_left ..

end ChaplyginBlowup
