import ChaplyginBlowup.SeedFriedrichsLinearizedTerms
import ChaplyginBlowup.SeedFriedrichsRadiusLoss

/-! The time-differentiated equations spend radius only on their
transport commutator. The zero-order term uses the actual gradient
norm of the original solution. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

set_option maxHeartbeats 8500000 in
theorem exists_friedrichsLinearizedLowerTerm_weighted_bound (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N (u w : List Space → L²),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      (∀ l e, IsSpatialWeakDerivative e (w l) (w (e::l))) →
      ∀ r : ℝ, 0 < r →
      let W (m : ℕ) := seedGevreyWeight r m
      let Y := coordinateWordSum (friedrichsDerivativeBlock b w)
      let S (i : Fin 3) := coordinateWordSum
        (friedrichsDerivativeBlock b (fun l => u (l++[axis i])))
      (∑ m ∈ range (N+1), W m*∑ I : Fin m → Fin 3,
        ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3,
          ‖friedrichsLinearizedLowerTerm n i u w ((List.ofFn J++List.ofFn I).map axis)‖) ≤
        C*(∑ i : Fin 3, ∑ m ∈ range (N+1), W m*S i m)*
          (∑ m ∈ range (N+1), W m*Y m) := by
  obtain ⟨C,hC,hProd⟩ := exists_friedrichsProduct_weighted_bound b hb
  let L : Finset (Σ j : ℕ, Fin j → Fin 3) := (range (b+1)).sigma fun _ => univ
  refine ⟨((L.card:ℝ)+1)*(2*C),by positivity,?_⟩
  intro n N u w hu hw r hr W Y S
  let A (i : Fin 3) := ∑ m ∈ range (N+1), W m*S i m
  let D := ∑ m ∈ range (N+1), W m*Y m
  let F (m : ℕ) (I : Fin m → Fin 3) (p : Σ j : ℕ, Fin j → Fin 3) (i : Fin 3) :=
    ‖friedrichsLinearizedLowerTerm n i u w ((List.ofFn p.2++List.ofFn I).map axis)‖
  let P (p : Σ j : ℕ, Fin j → Fin 3) (i : Fin 3) :=
    ∑ m ∈ range (N+1), W m*∑ I : Fin m → Fin 3, F m I p i
  have hW (m : ℕ) : 0 ≤ W m := (OpenAIWord.weight_pos hr m).le
  have hA (i : Fin 3) : 0 ≤ A i := sum_nonneg fun m _ =>
    mul_nonneg (hW m) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hD : 0 ≤ D := sum_nonneg fun m _ =>
    mul_nonneg (hW m) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hB (i : Fin 3) : ‖soundPrincipal (axis i)‖ ≤ 2 := by
    have he : ‖axis i‖ = 1 := by simp [axis,PiLp.norm_single]
    simpa only [he,mul_one] using soundPrincipal_norm_le (axis i)
  have hP (p : Σ j : ℕ, Fin j → Fin 3) (hp : p ∈ L) (i : Fin 3) :
      P p i ≤ (2*C)*A i*D := by
    let v (l : List Space) := u (l++[axis i])
    have hv (l : List Space) (e : Space) : IsSpatialWeakDerivative e (v l) (v (e::l)) :=
      hu (l++[axis i]) e
    have hLen : (List.ofFn p.2).length ≤ b := by
      rw [List.length_ofFn]
      exact Nat.lt_succ_iff.mp (mem_range.mp (Finset.mem_sigma.mp hp).1)
    have h := hProd n N w v hw hv (soundPrincipal (axis i)) (List.ofFn p.2) hLen r hr
    have hP' : P p i ≤ C*‖soundPrincipal (axis i)‖*D*A i := by
      dsimp only [P,F]
      simp_rw [friedrichsLinearizedLowerTerm_coordinateProduct]
      exact h
    refine hP'.trans ?_
    calc
      _ ≤ C*2*D*A i := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB i) hC.le) hD) (hA i)
      _ = _ := by ring
  have he :
      (∑ m ∈ range (N+1), W m*∑ I : Fin m → Fin 3,
        ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3, F m I ⟨j,J⟩ i) =
        ∑ p ∈ L, ∑ i : Fin 3, P p i := by
    calc
      _ = ∑ m ∈ range (N+1), W m*∑ I : Fin m → Fin 3, ∑ p ∈ L, ∑ i : Fin 3, F m I p i := by
        apply Finset.sum_congr rfl
        intro m _
        congr 1
        apply Finset.sum_congr rfl
        intro I _
        rw [show L = (range (b+1)).sigma (fun _ => univ) from rfl,Finset.sum_sigma']
      _ = ∑ m ∈ range (N+1), ∑ p ∈ L, ∑ i : Fin 3, W m*∑ I : Fin m → Fin 3, F m I p i := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_comm,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm,Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
  change (∑ m ∈ range (N+1), W m*∑ I : Fin m → Fin 3,
    ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3, F m I ⟨j,J⟩ i) ≤ _
  rw [he]
  calc
    _ ≤ ∑ _p ∈ L, ∑ i : Fin 3, (2*C)*A i*D :=
      Finset.sum_le_sum (fun p hp => Finset.sum_le_sum fun i _ => hP p hp i)
    _ = (L.card:ℝ)*((2*C)*(∑ i : Fin 3, A i)*D) := by
      simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((L.card:ℝ)+1)*((2*C)*(∑ i : Fin 3, A i)*D) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (sum_nonneg fun i _ => hA i)) hD)
    _ = _ := by ring

end ChaplyginBlowup.Seed
