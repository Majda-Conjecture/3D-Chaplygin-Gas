import ChaplyginBlowup.OpenAIGeometry.UnshiftedGevreyConvolution
import ChaplyginBlowup.SeedGevreyWordProducts
import ChaplyginBlowup.SpatialMollifierJets

/-! The principal and lower commutators use the same finite word
convolutions as the seed. The principal estimate spends one power of
the radius and the constant part of its coefficient is omitted. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 1300000 in
private theorem norm_mollifiedWord_le (n : ℕ) (u : L²) : ‖spatialMollifier n u‖ ≤ ‖u‖ := by
  have hnorm := spatialMollifier_norm_le (K := K) n
  exact ((spatialMollifier (K := K) n).le_of_opNorm_le hnorm u).trans_eq (one_mul _)

set_option maxHeartbeats 2400000 in
theorem principalCoefficient_budget_le_shifted_range (N : ℕ) {r : ℝ} (hr : 0 < r)
    (A : ℕ → ℝ) (hA : ∀ m, 0 ≤ A m) :
    r⁻¹*(∑ m ∈ range (N+1), seedGevreyWeight r m*(if m = 0 then 0 else A m)) ≤
      ∑ m ∈ range N, seedGevreyWeight r m*A (m+1) := by
  have hW (m : ℕ) : r⁻¹*seedGevreyWeight r (m+1) ≤ seedGevreyWeight r m := by
    have hId : r⁻¹*seedGevreyWeight r (m+1) = seedGevreyWeight r m/((m:ℝ)+1)^2 := by
      simp only [seedGevreyWeight,pow_succ r,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow]
      field_simp [hr.ne',OpenAIWord.factorial_cast_ne_zero m,
        show (m:ℝ)+1 ≠ 0 by positivity] <;> ring
    rw [hId]
    have h := show 1 ≤ ((m:ℝ)+1)^2 by nlinarith only [Nat.cast_nonneg (α := ℝ) m,sq_nonneg (m:ℝ)]
    exact div_le_self (OpenAIWord.weight_pos hr m).le h
  rw [Finset.mul_sum,Finset.sum_range_succ']
  simp only [if_true,mul_zero,add_zero,Nat.succ_ne_zero,if_false,← mul_assoc]
  exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hW m) (hA _)

theorem principalCoefficient_budget_le_shifted (N : ℕ) {r : ℝ} (hr : 0 < r)
    (A : ℕ → ℝ) (hA : ∀ m, 0 ≤ A m) :
    r⁻¹*(∑ m ∈ range (N+1), seedGevreyWeight r m*(if m = 0 then 0 else A m)) ≤
      ∑ m ∈ range (N+1), seedGevreyWeight r m*A (m+1) :=
  (principalCoefficient_budget_le_shifted_range N hr A hA).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
      fun m _ _ => mul_nonneg (OpenAIWord.weight_pos hr m).le (hA _))

set_option maxHeartbeats 5500000 in
theorem spatialPrincipalCommutator_gevrey_le (B : List Space → L² →L[ℝ] L²)
    (u : List Space → L²) (hu : ∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l)))
    (n N : ℕ) (i : Fin 3) {r : ℝ} (hr : 0 < r) :
    let A (m : ℕ) := if m = 0 then 0 else coordinateWordSum (fun I : List (Fin 3) => ‖B (I.map axis)‖) m
    let Y (m : ℕ) := coordinateWordSum (fun I : List (Fin 3) => ‖u (I.map axis)‖) m
    (∑ m ∈ range (N+1), seedGevreyWeight r m * ∑ I : Fin m → Fin 3,
      ‖spatialWeakCommutator B (fun j => spatialMollifierDerivative n (axis i) (u j))
          ((List.ofFn I).map axis)‖) ≤
      r⁻¹*(∑ m ∈ range (N+1), seedGevreyWeight r m*A m)*
        (∑ m ∈ range (N+1), (m:ℝ)*seedGevreyWeight r m*Y m) := by
  intro A Y
  let D (j : List Space) := spatialMollifierDerivative n (axis i) (u j)
  let Z (m : ℕ) := coordinateWordSum (fun I : List (Fin 3) => ‖D (I.map axis)‖) m
  have hA (m : ℕ) : 0 ≤ A m := by
    dsimp only [A]
    split_ifs
    · exact le_rfl
    · unfold coordinateWordSum
      exact Finset.sum_nonneg fun (I : Fin m → Fin 3) _ => norm_nonneg (B ((List.ofFn I).map axis))
  have hY (m : ℕ) : 0 ≤ Y m := by
    unfold Y coordinateWordSum
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hZ (m : ℕ) : Z m ≤ Y (m+1) := by
    calc
      _ ≤ coordinateWordSum (fun I : List (Fin 3) => ‖u ((i::I).map axis)‖) m := by
        apply Finset.sum_le_sum
        intro I _
        change ‖D ((List.ofFn I).map axis)‖ ≤ ‖u (axis i::(List.ofFn I).map axis)‖
        rw [show D ((List.ofFn I).map axis) = spatialMollifier n (u (axis i::(List.ofFn I).map axis)) from
          spatialMollifierDerivative_eq_of_weakDerivative n (hu _ (axis i))]
        exact norm_mollifiedWord_le n _
      _ ≤ _ := by
        change _ ≤ coordinateWordSum (fun I : List (Fin 3) => ‖u (I.map axis)‖) (m+1)
        rw [coordinateWordSum_succ]
        let F (k : Fin 3) := coordinateWordSum (fun I : List (Fin 3) => ‖u ((k::I).map axis)‖) m
        have hF (k : Fin 3) : 0 ≤ F k := by
          unfold F coordinateWordSum
          exact Finset.sum_nonneg fun _ _ => norm_nonneg _
        exact Finset.single_le_sum (f := F) (fun k _ => hF k) (Finset.mem_univ i)
  have hTerm (m : ℕ) :
      (∑ I : Fin m → Fin 3, ‖spatialWeakCommutator B D ((List.ofFn I).map axis)‖) ≤
        ∑ j ∈ range m, (m.choose (j+1):ℝ)*A (j+1)*Y (m-j) := by
    apply (spatialWeakCommutator_coordinateWordSum_le B D m).trans
    apply Finset.sum_le_sum
    intro j hj
    have hm : m-(j+1)+1 = m-j := by have := Finset.mem_range.mp hj; omega
    have h := mul_le_mul_of_nonneg_left (hZ (m-(j+1)))
      (mul_nonneg (Nat.cast_nonneg (m.choose (j+1))) (hA (j+1)))
    simpa only [hm,A,Nat.succ_ne_zero,if_false] using h
  calc
    _ ≤ ∑ m ∈ range (N+1), seedGevreyWeight r m *
        (∑ j ∈ range m, (m.choose (j+1):ℝ)*A (j+1)*Y (m-j)) :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hTerm m) (OpenAIWord.weight_pos hr m).le
    _ ≤ _ := by
      convert OpenAIWord.external_commutator_sum r hr N A Y hA hY using 1 <;>
        simp only [Finset.mul_sum,mul_assoc]

set_option maxHeartbeats 4700000 in
theorem spatialLowerCommutator_gevrey_le (B : List Space → L² →L[ℝ] L²)
    (u : List Space → L²) (n N : ℕ) {r : ℝ} (hr : 0 < r) :
    let A (m : ℕ) := coordinateWordSum (fun I : List (Fin 3) => ‖B (I.map axis)‖) m
    let Y (m : ℕ) := coordinateWordSum (fun I : List (Fin 3) => ‖u (I.map axis)‖) m
    (∑ m ∈ range (N+1), seedGevreyWeight r m * ∑ I : Fin m → Fin 3,
      ‖spatialWeakCommutator B (fun j => spatialMollifier n (u j)) ((List.ofFn I).map axis)‖) ≤
      (∑ m ∈ range (N+1), seedGevreyWeight r m*A m)*(∑ m ∈ range (N+1), seedGevreyWeight r m*Y m) := by
  intro A Y
  let D (j : List Space) := spatialMollifier n (u j)
  let Z (m : ℕ) := coordinateWordSum (fun I : List (Fin 3) => ‖D (I.map axis)‖) m
  have hA (m : ℕ) : 0 ≤ A m := by
    unfold A coordinateWordSum
    exact Finset.sum_nonneg fun (I : Fin m → Fin 3) _ => norm_nonneg (B ((List.ofFn I).map axis))
  have hY (m : ℕ) : 0 ≤ Y m := by
    unfold Y coordinateWordSum
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hZ (m : ℕ) : Z m ≤ Y m := by
    unfold Z Y D coordinateWordSum
    exact Finset.sum_le_sum fun _ _ => norm_mollifiedWord_le n _
  have hTerm (m : ℕ) :
      (∑ I : Fin m → Fin 3, ‖spatialWeakCommutator B D ((List.ofFn I).map axis)‖) ≤
        ∑ j ∈ range (m+1), (m.choose j:ℝ)*A j*Y (m-j) := by
    apply (spatialWeakCommutator_coordinateWordSum_le B D m).trans
    rw [Finset.sum_range_succ']
    refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hZ (m-(j+1)))
      (mul_nonneg (Nat.cast_nonneg (m.choose (j+1))) (hA (j+1)))) ?_
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA 0)) (hY _))
  calc
    _ ≤ ∑ m ∈ range (N+1), seedGevreyWeight r m *
        (∑ j ∈ range (m+1), (m.choose j:ℝ)*A j*Y (m-j)) :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hTerm m) (OpenAIWord.weight_pos hr m).le
    _ ≤ _ := by
      convert OpenAIWord.unshifted_product_sum r hr N A Y hA hY using 1 <;>
        simp only [Finset.mul_sum,mul_assoc]

end ChaplyginBlowup.Seed
