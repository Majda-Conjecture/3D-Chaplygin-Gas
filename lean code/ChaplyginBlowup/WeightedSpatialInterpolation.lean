import ChaplyginBlowup.CountedEndpointInterpolation
import ChaplyginBlowup.SpatialJetSupremum
import ChaplyginBlowup.WeightedAdjacentNorms

/-! Counted spatial interpolation on the measure given by the square
of the physical weight. Shorter coordinate words are included at each
exponent so that the term from the derivative of the weight is also
bounded at the neighboring order. -/

noncomputable section

open Finset Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

def coordinateWordsThrough : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | n+1 => insert [] ((univ : Finset (Fin 3)).biUnion
      fun i => (coordinateWordsThrough n).image (List.cons i))

theorem mem_coordinateWordsThrough {l : List (Fin 3)} {n : ℕ} :
    l ∈ coordinateWordsThrough n ↔ l.length ≤ n := by
  induction n generalizing l with
  | zero =>
    cases l <;> simp [coordinateWordsThrough]
  | succ n ih =>
    cases l with
    | nil => simp [coordinateWordsThrough]
    | cons i l =>
      simp [coordinateWordsThrough,ih]

/-- The exponent `2*m/j`, including infinity at zero. -/
def spatialInterpolationExponent (m j : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((j:ℝ)/(2*(m:ℝ))))⁻¹

private theorem spatialInterpolationExponent_pos_index {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    spatialInterpolationExponent m j = ENNReal.ofReal (2*(m:ℝ)/j) := by
  unfold spatialInterpolationExponent
  rw [← ENNReal.ofReal_inv_of_pos (show (0:ℝ) < (j:ℝ)/(2*(m:ℝ)) by positivity),inv_div]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem coordinateJet_hasCompactSupport {g : Space → E} (hK : HasCompactSupport g)
    (l : List (Fin 3)) : HasCompactSupport (coordinateJet g l) := by
  induction l with
  | nil => exact hK
  | cons i l ih => exact HasCompactSupport.fderiv_apply ℝ ih (axis i)

theorem one_le_spatialInterpolationExponent {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    1 ≤ spatialInterpolationExponent m j := by
  by_cases hz : j = 0
  · simp [hz,spatialInterpolationExponent]
  have hJ : 0 < j := Nat.pos_of_ne_zero hz
  have hJM : (j:ℝ) ≤ (m:ℝ) := by exact_mod_cast hj
  have hJ₀ : 0 < (j:ℝ) := by exact_mod_cast hJ
  rw [spatialInterpolationExponent_pos_index hm hJ]
  exact ENNReal.one_le_ofReal.mpr ((le_div_iff₀ hJ₀).mpr (by linarith))

set_option maxHeartbeats 9500000 in
/-- The derivative-word version of the counted inequality in the flow
argument. `L` controls the relative derivative of the density of the
weighted measure, so it is twice the logarithmic weight constant when
the density is the square of the weight. -/
theorem weighted_coordinateJet_interpolation
    {g : Space → E} (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hw₀ : ∀ x, 0 ≤ w x)
    {L : ℝ} (hL : 0 ≤ L) (hDw : ∀ i : Fin 3, ∀ x, ‖directional (axis i) w x‖ ≤ L*w x)
    {m : ℕ} (hm : 0 < m) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hLow : lpNorm g ∞ (densityMeasure w) ≤ U)
    (hHigh : ∀ l : List (Fin 3), l.length ≤ m → lpNorm (coordinateJet g l) 2 (densityMeasure w) ≤ V)
    {j : ℕ} (hj : j ≤ m) {l : List (Fin 3)} (hl : l.length ≤ j) :
    lpNorm (coordinateJet g l) (spatialInterpolationExponent m j) (densityMeasure w) ≤
      (2*(m:ℝ)+L)^((j:ℝ)*((m:ℝ)-j)/2)*U^(1-(j:ℝ)/m)*V^((j:ℝ)/m) := by
  let μ := densityMeasure w
  letI : IsLocallyFiniteMeasure μ :=
    IsLocallyFiniteMeasure.withDensity_ofReal (μ := volume) hw.continuous
  let K : ℝ := 2*(m:ℝ)+L
  let P := spatialInterpolationExponent m
  let B (n : ℕ) (s : List (Fin 3)) := lpNorm (coordinateJet g s) (P n) μ
  have hS (n : ℕ) : (coordinateWordsThrough n).Nonempty :=
    ⟨[],mem_coordinateWordsThrough.mpr (Nat.zero_le n)⟩
  let A (n : ℕ) := (coordinateWordsThrough n).sup' (hS n) (B n)
  have hA (n : ℕ) (s : List (Fin 3)) (hs : s.length ≤ n) : B n s ≤ A n :=
    le_sup' (B n) (mem_coordinateWordsThrough.mpr hs)
  have hA₀ (n : ℕ) : 0 ≤ A n := lpNorm_nonneg.trans (hA n [] (Nat.zero_le n))
  have hM : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hK : 1 ≤ K := by
    have hM₁ : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    dsimp only [K]
    linarith
  have hJet (s : List (Fin 3)) : ContDiff ℝ ∞ (coordinateJet g s) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hg.contDiffOn)
  have hMem (s : List (Fin 3)) (p : ℝ≥0∞) : MemLp (coordinateJet g s) p μ :=
    (hJet s).continuous.memLp_of_hasCompactSupport (coordinateJet_hasCompactSupport hgK s)
  have hA0 : A 0 ≤ U := by
    simpa only [A,coordinateWordsThrough,sup'_singleton,B,P,spatialInterpolationExponent,
      Nat.cast_zero,zero_div,ENNReal.ofReal_zero,ENNReal.inv_zero,coordinateJet,List.map_nil,
      orderedDerivative,μ] using hLow
  have hAm : A m ≤ V := by
    have hP : P m = 2 := by
      change spatialInterpolationExponent m m = 2
      rw [spatialInterpolationExponent_pos_index hm hm,
        mul_div_cancel_right₀ _ hM.ne']
      norm_num
    apply sup'_le
    intro s hs
    change lpNorm (coordinateJet g s) (P m) μ ≤ V
    rw [hP]
    exact hHigh s (mem_coordinateWordsThrough.mp hs)
  have hMid (k : ℕ) (hk : k+2 ≤ m) : (A (k+1))^2 ≤ K*(A k*A (k+2)) := by
    let p : ℝ := 2*(m:ℝ)/((k+1:ℕ):ℝ)
    have hp : 2 < p := by
      have hh : ((k+1:ℕ):ℝ) < (m:ℝ) := by exact_mod_cast (show k+1 < m by omega)
      exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have hUpper : p ≤ 2*(m:ℝ) := div_le_self (by positivity)
      (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k)))
    have hpMid : P (k+1) = ENNReal.ofReal p :=
      spatialInterpolationExponent_pos_index hm (Nat.zero_lt_succ k)
    have hpHigh : 1 ≤ P (k+2) := by
      change 1 ≤ spatialInterpolationExponent m (k+2)
      rw [spatialInterpolationExponent_pos_index hm (by omega)]
      have hk' : ((k+2:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast hk
      exact ENNReal.one_le_ofReal.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))
    have hHolder : ENNReal.HolderTriple (P k) (P (k+2)) (ENNReal.ofReal (p/2)) := by
      constructor
      change ((ENNReal.ofReal ((k:ℝ)/(2*(m:ℝ))))⁻¹)⁻¹ +
        ((ENNReal.ofReal (((k+2:ℕ):ℝ)/(2*(m:ℝ))))⁻¹)⁻¹ = (ENNReal.ofReal (p/2))⁻¹
      rw [inv_inv,inv_inv,← ENNReal.ofReal_inv_of_pos (show 0 < p/2 by linarith),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [p]
      push_cast
      field_simp [hM.ne']
      <;> ring
    letI : ENNReal.HolderTriple (P k) (P (k+2)) (ENNReal.ofReal (p/2)) := hHolder
    obtain ⟨s,hs,hMax⟩ := exists_mem_eq_sup' (hS (k+1)) (B (k+1))
    change A (k+1) = B (k+1) s at hMax
    have hs' := mem_coordinateWordsThrough.mp hs
    rw [hMax]
    cases s with
    | nil =>
      have h := lpNorm_sq_le_of_holder (by linarith : 0 < p) (hMem [] (P k)) (hMem [] (P (k+2)))
      change lpNorm (coordinateJet g []) (ENNReal.ofReal p) μ^2 ≤ B k []*B (k+2) [] at h
      rw [← hpMid] at h
      exact h.trans ((mul_le_mul (hA k [] (Nat.zero_le _)) (hA (k+2) [] (Nat.zero_le _))
        lpNorm_nonneg (hA₀ k)).trans (le_mul_of_one_le_left (mul_nonneg (hA₀ _) (hA₀ _)) hK))
    | cons i s =>
      have hsK : s.length ≤ k := by simpa using hs'
      have hdd : (i::i::s).length ≤ k+2 := by simp; omega
      have hd : (i::s).length ≤ k+2 := hs'.trans (by omega)
      have h := weighted_directional_lpNorm_sq_le (r := P k) (s := P (k+2))
        (hJet s) (coordinateJet_hasCompactSupport hgK s)
        hw hw₀ (axis i) hL hp (hDw i) hpHigh
      change lpNorm (coordinateJet g (i::s)) (ENNReal.ofReal p) μ^2 ≤
        B k s*((p-1)*B (k+2) (i::i::s)+L*B (k+2) (i::s)) at h
      rw [← hpMid] at h
      have hp₁ : 0 ≤ p-1 := by linarith
      have hCost : (p-1)*B (k+2) (i::i::s)+L*B (k+2) (i::s) ≤ K*A (k+2) := by
        calc
          _ ≤ (p-1)*A (k+2)+L*A (k+2) := add_le_add
            (mul_le_mul_of_nonneg_left (hA _ _ hdd) hp₁)
            (mul_le_mul_of_nonneg_left (hA _ _ hd) hL)
          _ = (p-1+L)*A (k+2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (hA₀ _)
      have hCost₀ : 0 ≤ (p-1)*B (k+2) (i::i::s)+L*B (k+2) (i::s) :=
        add_nonneg (mul_nonneg hp₁ lpNorm_nonneg) (mul_nonneg hL lpNorm_nonneg)
      exact h.trans ((mul_le_mul (hA _ _ hsK) hCost hCost₀ (hA₀ _)).trans_eq (by ring))
  exact (hA j l hl).trans (counted_interpolation_from_adjacent hm A hA₀
    (zero_lt_one.trans_le hK) hU hV hA0 hAm hMid hj)

end ChaplyginBlowup.Sobolev
