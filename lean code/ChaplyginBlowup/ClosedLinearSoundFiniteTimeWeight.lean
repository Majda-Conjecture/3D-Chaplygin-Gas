import ChaplyginBlowup.ClosedLinearSoundTimeStepWeight

/-! A finite time budget on the actual mean only needs spatial input up
to the same total order. The bound is taken after time differentiation. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 16500000 in
theorem closedLinearSound_finiteTimeGrades_le_totalWeight {T : ℝ} (hT : 0 < T)
    {ν : Measure Space} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre) (F u : SpaceTime → AcousticFibre)
    (N M b : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) {a r C Fcap Ucap : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hC : 0 ≤ C) (hFcap : 0 ≤ Fcap) (hUcap : 0 ≤ Ucap) :
    let S := Icc 0 T ×ˢ (univ : Set Space)
    let J (l : ℕ) (w : Space → AcousticFibre) (x : Space) := q • orderedWordJet axis w x l
    let U (j : ℕ) := profileSlabTimeSlice T u j t
    let G (j : ℕ) := profileSlabTimeSlice T F j t
    let B (i : Option (Fin 3)) (j : ℕ) := profileSlabTimeSlice T (A i) j t
    (∀ i, ContDiffOn ℝ ∞ (A i) S) → ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ u S →
    (∀ (s : Icc (0:ℝ) T) x, HasDerivWithinAt (fun v => u (v,x)) (closedLinearSoundRate A F u (s,x))
      (Icc 0 T) (s:ℝ)) →
    (∀ j < N, ∀ l, l+j+1 ≤ M → ∀ x, ‖orderedWordJet axis (B none j) x l‖ ≤ C*weight (l+j+1) a r) →
    (∀ j < N, ∀ (i : Fin 3) l, l+j < M → ∀ x, ‖orderedWordJet axis (B (some i) j) x l‖ ≤ C*weight (l+j) a r) →
    (∀ j < N, ∀ l, l+j+1 ≤ M → MemLp (J l (G j)) p ν ∧ lpNorm (J l (G j)) p ν ≤ Fcap*weight (l+j+1+b) a r) →
    (∀ l ≤ M, MemLp (J l (U 0)) p ν ∧ lpNorm (J l (U 0)) p ν ≤ Ucap*weight (l+b) a r) →
    let L := 1+12*C*(N:ℝ)
    ∀ j ≤ N, ∀ l, l+j ≤ M → MemLp (J l (U j)) p ν ∧
      lpNorm (J l (U j)) p ν ≤ ((Fcap+Ucap)*L^j)*weight (l+j+b) a r := by
  intro S J U G B hA hF hu hRate hB₀ hB₁ hG hBase L
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  let H (k : ℕ) := (Fcap+Ucap)*L^k
  have hH (k : ℕ) : 0 ≤ H k := mul_nonneg (add_nonneg hFcap hUcap) (pow_nonneg (zero_le_one.trans hL) _)
  have hMono {i j : ℕ} (h : i ≤ j) : H i ≤ H j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL h) (add_nonneg hFcap hUcap)
  have hFH (k : ℕ) : Fcap ≤ H k := (by simpa only [H,pow_zero,mul_one] using le_add_of_nonneg_right hUcap :
    Fcap ≤ H 0).trans (hMono (Nat.zero_le _))
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk l hl
    cases k with
    | zero =>
      obtain ⟨hLp,hBound⟩ := hBase l (by omega)
      refine ⟨hLp,hBound.trans (mul_le_mul_of_nonneg_right ?_ (by unfold weight; positivity))⟩
      simpa only [H,pow_zero,mul_one] using (le_add_of_nonneg_left hFcap : Ucap ≤ Fcap+Ucap)
    | succ n =>
      have hn : n < N := Nat.lt_of_succ_le hk
      have hprev (j : ℕ) (hj : j ≤ n) (d : ℕ) (hd : d ≤ l+1) :
          MemLp (J d (U j)) p ν ∧ lpNorm (J d (U j)) p ν ≤ H j*weight (d+j+b) a r :=
        ih j (Nat.lt_succ_of_le hj) (by omega) d (by omega)
      have hStep := closedLinearSound_timeStep_le_totalWeight hT hp A F u n l b t q H ha hr hC
        (fun j _ => hH j) hA hF hu hRate
        (fun j hj d hd => hB₀ j (hj.trans_lt hn) d (by omega))
        (fun j hj i d hd => hB₁ j (hj.trans_lt hn) i d (by omega)) hprev (hG n hn l (by omega))
      refine ⟨hStep.1,hStep.2.trans (mul_le_mul_of_nonneg_right ?_ (by unfold weight; positivity))⟩
      have hSum : (∑ j ∈ Finset.range (n+1), H (n-j)) ≤ (N:ℝ)*H n := calc
        _ ≤ ∑ _j ∈ Finset.range (n+1), H n := Finset.sum_le_sum fun _ _ => hMono (Nat.sub_le _ _)
        _ = ((n+1:ℕ):ℝ)*H n := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        _ ≤ (N:ℝ)*H n := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (hH n)
      calc
        _ ≤ H n+12*C*((N:ℝ)*H n) := add_le_add (hFH n) (mul_le_mul_of_nonneg_left hSum (by positivity))
        _ = (Fcap+Ucap)*L^(n+1) := by simp only [H,pow_succ,L]; ring

end ChaplyginBlowup.Acoustic
