import ChaplyginBlowup.AcousticActualPressureBudget
import ChaplyginBlowup.AcousticPressureWordBound

/-! Recover lower-order pressure from the raw source of the same
solution before applying the Bessel gain. The pressure gradient does
not have to be added to the predecessor norm in (3.74). -/

noncomputable section

open Finset Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 13500000 in
theorem acousticPressure_fixedBase_wordBound
    {T κ : ℝ} (hκ : 0 < κ) {ρ : ℝ → Space → ℝ} {n b : ℕ} (hbn : b ≤ n)
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ H S F) :
    let V := Y.raw-Y.gradient
    let A (l : List Space) := spaceFirstSlabMultiplier (H l)
    ∀ {D B M : ℝ}, 0 ≤ D → 0 ≤ B → 0 ≤ M →
      ‖A []‖ ≤ D →
      (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b → ‖A (I.map axis)‖ ≤ B) →
      (∀ j ≤ b, spatialWordMaximum Y.raw j ≤ M) →
    let R := max 2 ((2:ℝ)^b*B/κ)
    ∀ j ≤ b, spatialWordMaximum V j ≤ R^(1+2*b)*((κ+D)*M/κ) := by
  intro V A D B M hD hB hM hA₀ hA hRaw
  exact pressureRemainder_wordBound_of_densityEquation hκ b A Y.raw Y.gradient
    (fun l hl => (Y.density_equation l (hl.trans hbn)).1) hD hB hM hA₀ hA hRaw

set_option maxHeartbeats 20000000 in
theorem exists_acousticPressure_fixedOrder_bound :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T κ : ℝ} (hκ : 0 < κ) {ρ : ℝ → Space → ℝ} {n b m : ℕ}
      (hb : 4 ≤ b) (hbm : b ≤ m) (hmn : m ≤ n)
      {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ H S F),
    let V := Y.raw-Y.gradient
    ∀ {D B₀ B₁ L M : ℝ}, 0 ≤ D → 0 < B₀ → 0 ≤ B₁ → 0 ≤ L → 0 ≤ M →
    (∀ᵐ z ∂labelSlabMeasure T, ‖densityOperator (ρ z.1) z.2‖ ≤ D) →
    (∀ j ≤ b, spatialWordMaximum V j ≤ L) →
    (∀ j ≤ m, spatialWordMaximum Y.raw j ≤ M) →
    (∀ᵐ t ∂timeMeasure T,
      let d (j : List Space) := orderedDerivative j (fun x => ρ t x-1)
      ContDiff ℝ ∞ (ρ t) ∧
      (∀ j : List Space, j.length ≤ m → MemLp (d j) 2 (volume : Measure Space)) ∧
      (∀ J : List (Fin 3), J.length ≤ b → lpNorm (d (J.map axis)) 2 volume ≤ B₀) ∧
      ∀ J : List (Fin 3), J.length ≤ m → lpNorm (d (J.map axis)) 2 volume ≤ B₁) →
    let A := K*(6:ℝ)^m*B₀
    let E := (κ+D)*M+K*(2:ℝ)^m*B₁*((3:ℝ)^(b+1)*L)
    let R := max 2 (A/κ)
    ∀ j ≤ m, spatialWordMaximum Y.gradient j ≤ M+R^(1+2*(m-b))*(L+E/κ) := by
  obtain ⟨K,hK,hPressure⟩ := exists_tame_acousticPressure_commutator_bound
  refine ⟨K,hK,?_⟩
  intro T κ hκ ρ n b m hb hbm hmn hρ H S F Y V D B₀ B₁ L M
    hD hB₀ hB₁ hL hM hρD hLow hRaw hρSob A E R
  let X (j : ℕ) := (range (b+j+1)).sup' ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩ (spatialWordMaximum V)
  let Q := L+E/κ
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hQ : 0 ≤ Q := add_nonneg hL (div_nonneg hE hκ.le)
  have hR : 2 ≤ R := le_max_left _ _
  have hR₁ : 1 ≤ R := one_le_two.trans hR
  have hAR : A/κ ≤ R := le_max_right _ _
  have hX (j k : ℕ) (hk : k ≤ b+j) : spatialWordMaximum V k ≤ X j :=
    le_sup' (spatialWordMaximum V) (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hX₀ (j : ℕ) : 0 ≤ X j :=
    (spatialWordMaximum_nonneg V 0).trans (hX j 0 (Nat.zero_le _))
  have hOrder (j : ℕ) (hj : b+j+1 ≤ m) :
      spatialWordMaximum V (b+j+1) ≤ A/κ*X j+E/κ := by
    let r := b+j+1
    have hRec := hPressure (T := T) (κ := κ) (m := r) hb (by dsimp only [r]; omega)
      (hj.trans hmn) Y hD hB₀ hB₁ hL (hX₀ j) hρD hLow
      (fun i hi => hX j i (by dsimp only [r] at hi; omega))
      (hρSob.mono fun t ht =>
        ⟨ht.1,fun J hJ => ht.2.1 J (hJ.trans hj),ht.2.2.1,fun J hJ => ht.2.2.2 J (hJ.trans hj)⟩)
    apply sup'_le
    intro i _
    let l := (List.ofFn i).map axis
    have h := (hRec i).2
    have hr : ‖Y.raw l‖ ≤ M := (norm_weakWord_le_maximum Y.raw i).trans (hRaw r hj)
    have hc : κ*‖Y.gradient l‖ ≤ D*M+K*(2:ℝ)^r*(B₁*((3:ℝ)^(b+1)*L)+B₀*((3:ℝ)^r*X j)) :=
      h.trans (add_le_add (mul_le_mul_of_nonneg_left hr hD) le_rfl)
    have hWord : κ*‖V l‖ ≤ A*X j+E := by
      have h26 : (2:ℝ)^r*(3:ℝ)^r ≤ (6:ℝ)^m := by
        rw [← mul_pow,show (2:ℝ)*3 = 6 by norm_num]
        exact pow_le_pow_right₀ (by norm_num) hj
      have h2 : (2:ℝ)^r ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hj
      calc
        _ ≤ κ*(‖Y.raw l‖+‖Y.gradient l‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hκ.le
        _ ≤ κ*M+(D*M+K*(2:ℝ)^r*(B₁*((3:ℝ)^(b+1)*L)+B₀*((3:ℝ)^r*X j))) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_left hr hκ.le) hc
        _ = (K*((2:ℝ)^r*(3:ℝ)^r)*B₀)*X j+((κ+D)*M+K*(2:ℝ)^r*B₁*((3:ℝ)^(b+1)*L)) := by ring
        _ ≤ _ := by
          dsimp only [A,E]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h26 hK.le) hB₀.le) (hX₀ j))
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK.le) hB₁) (by positivity)))
    change ‖V l‖ ≤ _
    calc
      _ ≤ (A*X j+E)/κ := (le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hWord)
      _ = _ := by ring
  have hStart : X 0 ≤ R^1*Q := by
    apply sup'_le
    intro j hj
    have hj' : j ≤ b := by have h := mem_range.mp hj; omega
    exact (hLow j hj').trans ((le_add_of_nonneg_right (div_nonneg hE hκ.le)).trans
      (le_mul_of_one_le_left hQ (by simpa only [pow_one] using hR₁)))
  have hStep (j : ℕ) (hj : j < m-b) : X (j+1) ≤ R^1*(X j+Q) := by
    rw [pow_one,mul_add]
    apply sup'_le
    intro k hk
    have hk' : k ≤ b+j+1 := by have h := mem_range.mp hk; omega
    obtain hlt | he := hk'.lt_or_eq
    · exact (hX j k (by omega)).trans ((le_mul_of_one_le_left (hX₀ j) hR₁).trans
        (le_add_of_nonneg_right (by positivity)))
    · rw [he]
      exact (hOrder j (by omega)).trans (add_le_add (mul_le_mul_of_nonneg_right hAR (hX₀ j))
        ((le_add_of_nonneg_left hL).trans (le_mul_of_one_le_left hQ hR₁)))
  have hAll := weightedInverse_baseOrderBudget (a := 1) (b := m-b) hR X (fun _ => Q) hQ
    monotone_const hStart hStep
  intro j hj
  apply sup'_le
  intro i _
  let l := (List.ofFn i).map axis
  have hV : ‖V l‖ ≤ R^(1+2*(m-b))*Q := by
    have h := (norm_weakWord_le_maximum V i).trans ((hX (m-b) j (by omega)).trans hAll)
    simpa only [one_add_one_eq_two] using h
  have hEq : Y.gradient l = Y.raw l-V l := by dsimp only [V]; simp
  change ‖Y.gradient l‖ ≤ _
  rw [hEq]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_weakWord_le_maximum Y.raw i).trans (hRaw j hj)) hV)

end ChaplyginBlowup.Acoustic
