import ChaplyginBlowup.WeakMultiplierTameNorm
import ChaplyginBlowup.WeightedInverseBaseBudget

/-! The finite triangular estimate for the exact differentiated density
equation, before any particular representation of the pressure potential. -/

noncomputable section

open Finset MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 13500000 in
theorem pressureRemainder_wordBound_of_densityEquation {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {κ D B M : ℝ} (hκ : 0 < κ) (b : ℕ)
    (A : List Space → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (raw grad : List Space → HilbertSpatialL2 K)
    (hEq : ∀ l : List Space, l.length ≤ b →
      κ*‖grad l‖ ≤ ‖A [] (raw l)+spatialWeakCommutator A (raw-grad) l‖)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hA₀ : ‖A []‖ ≤ D)
    (hA : ∀ I : List (Fin 3), I ≠ [] → I.length ≤ b → ‖A (I.map axis)‖ ≤ B)
    (hRaw : ∀ j ≤ b, spatialWordMaximum raw j ≤ M) :
    let R := max 2 ((2:ℝ)^b*B/κ)
    ∀ j ≤ b, spatialWordMaximum (raw-grad) j ≤ R^(1+2*b)*((κ+D)*M/κ) := by
  intro R
  let V := raw-grad
  let E := (κ+D)*M/κ
  let X (j : ℕ) := (range (j+1)).sup' ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩ (spatialWordMaximum V)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hR : 2 ≤ R := le_max_left _ _
  have hR₁ : 1 ≤ R := one_le_two.trans hR
  have hA' : (2:ℝ)^b*B/κ ≤ R := le_max_right _ _
  have hX (j k : ℕ) (hkj : k ≤ j) : spatialWordMaximum V k ≤ X j :=
    le_sup' (spatialWordMaximum V) (mem_range.mpr (Nat.lt_succ_of_le hkj))
  have hX₀ (j : ℕ) : 0 ≤ X j := (spatialWordMaximum_nonneg V 0).trans (hX j 0 (Nat.zero_le _))
  have hOrder (j : ℕ) (hj : j ≤ b) {U : ℝ} (hU : 0 ≤ U)
      (hPrev : ∀ k < j, spatialWordMaximum V k ≤ U) :
      spatialWordMaximum V j ≤ E+((2:ℝ)^b*B/κ)*U := by
    apply sup'_le
    intro i _
    let I := List.ofFn i
    let l := I.map axis
    have hI : I.length = j := List.length_ofFn
    have hl : l.length ≤ b := by simpa only [l,List.length_map,hI] using hj
    have hComm := norm_spatialWeakCommutator_le_of_operatorBound A V I hB hU
      (fun J hJe hJ => hA J hJe (by omega)) (fun k hk => hPrev k (hI ▸ hk))
    have hComm' : ‖spatialWeakCommutator A V l‖ ≤ (2:ℝ)^b*B*U := by
      rw [hI] at hComm
      exact hComm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hB) hU)
    have hu : ‖raw l‖ ≤ M := (norm_weakWord_le_maximum raw i).trans (hRaw j hj)
    have hp := hEq l hl
    change κ*‖grad l‖ ≤ ‖A [] (raw l)+spatialWeakCommutator A V l‖ at hp
    have hb : κ*‖V l‖ ≤ (κ+D)*M+(2:ℝ)^b*B*U := by
      calc
        _ ≤ κ*(‖raw l‖+‖grad l‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hκ.le
        _ = κ*‖raw l‖+κ*‖grad l‖ := mul_add _ _ _
        _ ≤ κ*M+(D*M+(2:ℝ)^b*B*U) := add_le_add (mul_le_mul_of_nonneg_left hu hκ.le)
          (hp.trans ((norm_add_le _ _).trans (add_le_add
            (((A []).le_of_opNorm_le hA₀ _).trans (mul_le_mul_of_nonneg_left hu hD)) hComm')))
        _ = _ := by ring
    change ‖V l‖ ≤ _
    calc
      _ ≤ ((κ+D)*M+(2:ℝ)^b*B*U)/κ := (le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hb)
      _ = _ := by dsimp only [E]; ring
  have hStart : X 0 ≤ R^1*E := by
    apply sup'_le
    intro j hj
    have hj' : j = 0 := by have h := mem_range.mp hj; omega
    subst j
    have hh : spatialWordMaximum V 0 ≤ E := by
      simpa only [mul_zero,add_zero] using
        hOrder 0 (Nat.zero_le _) (U := 0) le_rfl (fun _ h => (Nat.not_lt_zero _ h).elim)
    rw [pow_one]
    exact hh.trans (le_mul_of_one_le_left hE hR₁)
  have hStep (j : ℕ) (hj : j < b) : X (j+1) ≤ R^1*(X j+E) := by
    rw [pow_one,mul_add]
    apply sup'_le
    intro k hk
    have hk' : k ≤ j+1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    obtain hlt | he := hk'.lt_or_eq
    · exact (hX j k (by omega)).trans ((le_mul_of_one_le_left (hX₀ j) hR₁).trans
        (le_add_of_nonneg_right (by positivity)))
    · rw [he]
      have hh := hOrder (j+1) (Nat.succ_le_of_lt hj) (hX₀ j)
        (fun i hi => hX j i (Nat.lt_succ_iff.mp hi))
      rw [add_comm E] at hh
      exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right hA' (hX₀ j))
        (le_mul_of_one_le_left hE hR₁))
  have hAll := weightedInverse_baseOrderBudget (a := 1) (b := b) hR X (fun _ => E) hE
    monotone_const hStart hStep
  intro j hj
  exact (hX b j hj).trans (by simpa only [one_add_one_eq_two] using hAll)

end ChaplyginBlowup.Acoustic
