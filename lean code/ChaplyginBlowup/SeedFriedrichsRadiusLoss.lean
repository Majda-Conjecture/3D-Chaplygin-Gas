import ChaplyginBlowup.SeedFriedrichsBlockTerms
import ChaplyginBlowup.OpenAIGeometry.UnshiftedGevreyConvolution

/-! The actual outer commutator of the symmetric acoustic Friedrichs
equation has the same radius loss as the Euler transport commutator. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

set_option maxHeartbeats 6200000 in
theorem exists_friedrichsOuterCommutator_weighted_loss (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N (u w : List Space → L²),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      (∀ l e, IsSpatialWeakDerivative e (w l) (w (e::l))) →
      ∀ (J : List (Fin 3)), J.length ≤ b → ∀ r : ℝ, 0 < r →
      let A := coordinateWordSum (friedrichsDerivativeBlock b u)
      let Y := coordinateWordSum (friedrichsDerivativeBlock b w)
      (∑ m ∈ range (N+1), seedGevreyWeight r m*
        (∑ i : Fin 3, ∑ I : Fin m → Fin 3, ‖friedrichsOuterCommutator n u w i J (List.ofFn I)‖)) ≤
        C*r⁻¹*(∑ m ∈ range (N+1), seedGevreyWeight r m*A m)*
          (∑ m ∈ range (N+1), (m:ℝ)*seedGevreyWeight r m*Y m) := by
  obtain ⟨C,hC,hOuter⟩ := exists_friedrichsOuterCommutator_bound b hb
  refine ⟨C,hC,?_⟩
  intro n N u w hu hw J hJ r hr A Y
  have ha (m : ℕ) : 0 ≤ A m := by
    unfold A coordinateWordSum friedrichsDerivativeBlock
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hy (m : ℕ) : 0 ≤ Y m := by
    unfold Y coordinateWordSum friedrichsDerivativeBlock
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  let F (m : ℕ) := ∑ j ∈ range m, (m.choose (j+1):ℝ)*A (j+1)*Y (m-j)
  have hF (m : ℕ) :
      (∑ i : Fin 3, ∑ I : Fin m → Fin 3, ‖friedrichsOuterCommutator n u w i J (List.ofFn I)‖) ≤ C*F m :=
    hOuter n m u w hu hw J hJ
  have hNorm : (∑ m ∈ range (N+1), seedGevreyWeight r m*(C*F m)) =
      C*(∑ m ∈ range (N+1), ∑ j ∈ range m, seedGevreyWeight r m*(m.choose (j+1):ℝ)*A (j+1)*Y (m-j)) := by
    simp only [F,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ ≤ ∑ m ∈ range (N+1), seedGevreyWeight r m*(C*F m) :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hF m) (OpenAIWord.weight_pos hr m).le
    _ = _ := hNorm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (OpenAIWord.external_commutator_sum r hr N A Y ha hy)
      hC.le).trans_eq (by ring)

set_option maxHeartbeats 10200000 in
/-- The derivative source of the sum of the actual Sobolev blocks
has a radius loss independent of the number of outer derivatives. -/
theorem exists_friedrichsBlockSource_weighted_loss (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N (u w : List Space → L²),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      (∀ l e, IsSpatialWeakDerivative e (w l) (w (e::l))) →
      ∀ r : ℝ, 0 < r →
      let A := coordinateWordSum (friedrichsDerivativeBlock b u)
      let Y := coordinateWordSum (friedrichsDerivativeBlock b w)
      let S := ∑ m ∈ range (N+1), seedGevreyWeight r m*A m
      let D := ∑ m ∈ range (N+1), (m:ℝ)*seedGevreyWeight r m*Y m
      (∑ m ∈ range (N+1), seedGevreyWeight r m*∑ I : Fin m → Fin 3,
        ∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ∑ i : Fin 3,
          ‖friedrichsOuterCommutator n u w i (List.ofFn J) (List.ofFn I)‖) ≤ C*r⁻¹*S*D := by
  obtain ⟨C,hC,hLoss⟩ := exists_friedrichsOuterCommutator_weighted_loss b hb
  let L : Finset (Σ j : ℕ, Fin j → Fin 3) := (range (b+1)).sigma fun _ => univ
  refine ⟨C*((L.card:ℝ)+1),by positivity,?_⟩
  intro n N u w hu hw r hr A Y S D
  let V (m : ℕ) (I : Fin m → Fin 3) (p : Σ j : ℕ, Fin j → Fin 3) (i : Fin 3) :=
    ‖friedrichsOuterCommutator n u w i (List.ofFn p.2) (List.ofFn I)‖
  let W (m : ℕ) := seedGevreyWeight r m
  let Q (p : Σ j : ℕ, Fin j → Fin 3) :=
    ∑ m ∈ range (N+1), W m*∑ i : Fin 3, ∑ I : Fin m → Fin 3, V m I p i
  have hQ (p : Σ j : ℕ, Fin j → Fin 3) (hp : p ∈ L) :
      Q p ≤ C*r⁻¹*S*D := by
    have h := Nat.lt_succ_iff.mp (mem_range.mp (Finset.mem_sigma.mp hp).1)
    exact hLoss n N u w hu hw (List.ofFn p.2) (by simpa only [List.length_ofFn] using h) r hr
  have hEq :
      (∑ m ∈ range (N+1), W m*∑ I : Fin m → Fin 3, ∑ j ∈ range (b+1),
        ∑ J : Fin j → Fin 3, ∑ i : Fin 3, V m I ⟨j,J⟩ i) = ∑ p ∈ L, Q p := by
    calc
      _ = ∑ m ∈ range (N+1), W m*∑ I : Fin m → Fin 3, ∑ p ∈ L, ∑ i : Fin 3, V m I p i := by
        apply Finset.sum_congr rfl
        intro m _
        congr 1
        apply Finset.sum_congr rfl
        intro I _
        rw [show L = (range (b+1)).sigma (fun _ => univ) from rfl,Finset.sum_sigma']
      _ = ∑ m ∈ range (N+1), ∑ p ∈ L, W m*∑ i : Fin 3, ∑ I : Fin m → Fin 3, V m I p i := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_comm,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        congr 1
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hW (m : ℕ) : 0 ≤ W m := (OpenAIWord.weight_pos hr m).le
  have hS : 0 ≤ S := sum_nonneg fun m _ =>
    mul_nonneg (hW m) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hD : 0 ≤ D := sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hW m)) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  rw [hEq]
  calc
    _ ≤ ∑ _p ∈ L, C*r⁻¹*S*D := Finset.sum_le_sum hQ
    _ = (L.card:ℝ)*(C*r⁻¹*S*D) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((L.card:ℝ)+1)*(C*r⁻¹*S*D) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg (mul_nonneg hC.le (inv_nonneg.mpr hr.le)) hS) hD)
    _ = _ := by ring

end ChaplyginBlowup.Seed
