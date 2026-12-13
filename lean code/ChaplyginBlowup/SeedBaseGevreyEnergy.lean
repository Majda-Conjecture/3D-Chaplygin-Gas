import ChaplyginBlowup.SeedBaseDerivativesL2
import ChaplyginBlowup.GevreyEnergyWeights

/-! The uniform seed base Gevrey series with the fixed inhomogeneous
Sobolev order of the supplement. The spatial norms use the physical
derivatives of the actual compactly supported base field. -/

noncomputable section

open Finset MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

/-- The physical integer Sobolev norm of the ordered derivatives of order m. -/
def seedBaseArraySobolevSize (X : ℝ) (b m : ℕ) : ℝ :=
  Real.sqrt (∑ k ∈ range (b+1), (b.choose k:ℝ)*
    ∑ w : Fin (m+k) → Fin 3, ∑ i : Fin 3,
      (lpNorm (fun x => (iteratedFDeriv ℝ (m+k) (fun y => seedBaseField X y i) x)
        (fun j => axis (w j))) 2 (volume : Measure Space))^2)

private theorem seed_factorial_shift_bounded (m k : ℕ) :
    ((m+k).factorial:ℝ)^2 ≤ (4:ℝ)^(k*(m+k))*(m.factorial:ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        _ ≤ (4:ℝ)^(m+k)*((m+k).factorial:ℝ)^2 := seed_fullFactorial_shift (m+k)
        _ ≤ (4:ℝ)^(m+k)*((4:ℝ)^(k*(m+k))*(m.factorial:ℝ)^2) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (4:ℝ)^((m+k)+k*(m+k))*(m.factorial:ℝ)^2 := by rw [← mul_assoc,← pow_add]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply pow_le_pow_right₀ (by norm_num)
          calc
            m+k+k*(m+k) = (k+1)*(m+k) := by rw [Nat.succ_mul,add_comm (m+k)]
            _ ≤ (k+1)*(m+(k+1)) := Nat.mul_le_mul_left _ (by omega)

set_option maxHeartbeats 9000000 in
theorem exists_seedBaseArraySobolevSize_gevrey (b : ℕ) :
    ∃ A R : ℝ, 0 ≤ A ∧ 0 < R ∧ ∀ X : ℝ, 2 ≤ X → ∀ m : ℕ,
      seedBaseArraySobolevSize X b m ≤ A*R^m*(m.factorial:ℝ)^2 := by
  obtain ⟨A,R,hA,hR,hLp⟩ := exists_seedBaseField_spatialDerivativeL2_uniform
  let Q := max 1 R
  let D := A*Q^b*(4:ℝ)^(b*b)
  let S := Q*(4:ℝ)^b
  have hQ : 1 ≤ Q := le_max_left _ _
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hS : 0 < S := by dsimp only [S]; positivity
  refine ⟨(2:ℝ)^b*(3:ℝ)^(b+1)*D,3*S,by positivity,by positivity,?_⟩
  intro X hX m
  let C := D*S^m*(m.factorial:ℝ)^2
  let N := (3:ℝ)^(m+b+1)*(2:ℝ)^b
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hN : 1 ≤ N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hJet (k : ℕ) (hk : k ≤ b) (w : Fin (m+k) → Fin 3) (i : Fin 3) :
      lpNorm (fun x => (iteratedFDeriv ℝ (m+k) (fun y => seedBaseField X y i) x)
        (fun j => axis (w j))) 2 (volume : Measure Space) ≤ C := calc
    _ ≤ A*R^(m+k)*((m+k).factorial:ℝ)^2 := (hLp X hX i _ w).2
    _ ≤ A*Q^(m+b)*((4:ℝ)^(b*(m+b))*(m.factorial:ℝ)^2) := by
      have hR' : R^(m+k) ≤ Q^(m+b) :=
        (pow_le_pow_left₀ hR.le (le_max_right _ _) _).trans (pow_le_pow_right₀ hQ (Nat.add_le_add_left hk m))
      have hF := (seed_factorial_shift_bounded m k).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
          (Nat.mul_le_mul hk (Nat.add_le_add_left hk m))) (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hR' hA) hF (by positivity) (by positivity)
    _ = _ := by
      dsimp only [C,D,S]
      rw [Nat.mul_add,pow_add Q m b,pow_add (4:ℝ) (b*m) (b*b),pow_mul (4:ℝ) b m,mul_pow]
      ring
  have hSum :
      ∑ k ∈ range (b+1), (b.choose k:ℝ)*
        ∑ w : Fin (m+k) → Fin 3, ∑ i : Fin 3,
          (lpNorm (fun x => (iteratedFDeriv ℝ (m+k) (fun y => seedBaseField X y i) x)
            (fun j => axis (w j))) 2 (volume : Measure Space))^2 ≤ N*C^2 := calc
    _ ≤ ∑ k ∈ range (b+1), (b.choose k:ℝ)*((3:ℝ)^(m+b+1)*C^2) := by
      apply sum_le_sum
      intro k hk
      have hk' : k ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hk)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ _ : Fin (m+k) → Fin 3, ∑ _ : Fin 3, C^2 := by
          apply sum_le_sum
          intro w _
          apply sum_le_sum
          intro i _
          exact pow_le_pow_left₀ lpNorm_nonneg (hJet k hk' w i) 2
        _ = (3:ℝ)^(m+k+1)*C^2 := by
          simp only [sum_const,card_univ,Fintype.card_fin,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow,
            Nat.cast_ofNat,pow_succ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg _)
    _ = _ := by
      rw [← sum_mul]
      have h := (add_pow (1:ℝ) 1 b).symm
      simp only [one_pow,one_mul,mul_one,one_add_one_eq_two] at h
      rw [h]
      dsimp only [N]
      ring
  have hNC : seedBaseArraySobolevSize X b m ≤ N*C := by
    apply (Real.sqrt_le_left (mul_nonneg (zero_le_one.trans hN) hC)).mpr
    refine hSum.trans ?_
    calc
      N*C^2 ≤ (N*N)*C^2 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hN) hN) (sq_nonneg _)
      _ = (N*C)^2 := by ring
  refine hNC.trans_eq ?_
  dsimp only [N,C]
  rw [Nat.add_assoc m b 1,pow_add (3:ℝ) m (b+1),mul_pow]
  ring

theorem exists_seedBaseGevreyEnergy_uniform (b : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X →
      let term (m : ℕ) := r^m/(m.factorial:ℝ)^2*seedBaseArraySobolevSize X b m
      Summable term ∧ ∑' m, term m ≤ C := by
  obtain ⟨A,R,hA,hR,hAll⟩ := exists_seedBaseArraySobolevSize_gevrey b
  refine ⟨(2*R)⁻¹,2*A,by positivity,by positivity,?_⟩
  intro X hX
  exact gevrey_series_of_derivative_bound hA hR (fun _ => Real.sqrt_nonneg _) (hAll X hX)

end ChaplyginBlowup.Seed
