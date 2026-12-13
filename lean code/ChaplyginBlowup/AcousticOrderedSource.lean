import ChaplyginBlowup.AcousticCountedNorm

/-! Consider the terms in which exactly one spatial derivative falls on a coefficient.
Reindexing the finite sum for each possible position preserves the sum of squares of the unknowns and gives a factor linear in the order. -/

noncomputable section

open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

variable {X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a fixed derivative position, deleting it gives a product of the
coefficient index and the remaining ordered indices. The cost of summing
over positions is exactly linear in the order. -/
theorem ordered_first_coefficient_bound {d n : ℕ}
    (a : Fin d → X → E →L[ℝ] F) (u : (Fin n → Fin d) → X → E) (x : X) :
    componentNorm (fun (I : Fin (n+1) → Fin d) z =>
      ∑ k : Fin (n+1), a (I k) z (u (k.removeNth I) z)) x ≤
        ((n:ℝ)+1) * componentNorm a x * componentNorm u x := by
  let term (k : Fin (n+1)) (I : Fin (n+1) → Fin d) := a (I k) x (u (k.removeNth I) x)
  let y (k : Fin (n+1)) : PiLp 2 (fun _ : (Fin (n+1) → Fin d) => F) := WithLp.toLp 2 (term k)
  have bound (k : Fin (n+1)) : ‖y k‖ ≤ componentNorm a x * componentNorm u x := by
    have H : (∑ I, ‖term k I‖^2) ≤ (∑ i : Fin d, ‖a i x‖^2) * (∑ J, ‖u J x‖^2) := by
      calc
        _ ≤ ∑ I : Fin (n+1) → Fin d, ‖a (I k) x‖^2 * ‖u (k.removeNth I) x‖^2 := by
          apply Finset.sum_le_sum
          intro I _
          exact (pow_le_pow_left₀ (norm_nonneg _) ((a (I k) x).le_opNorm (u (k.removeNth I) x)) 2).trans_eq
            (mul_pow ..)
        _ = ∑ ij : Fin d × (Fin n → Fin d), ‖a ij.1 x‖^2 * ‖u ij.2 x‖^2 :=
          Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => Fin d) k).symm _ _ (fun _ => rfl)
        _ = _ := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          change (∑ J, ‖a i x‖^2 * ‖u J x‖^2) = ‖a i x‖^2 * ∑ J, ‖u J x‖^2
          rw [Finset.mul_sum]
    rw [PiLp.norm_eq_of_L2]
    refine (Real.sqrt_le_sqrt H).trans_eq ?_
    rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  have sqsum : ‖∑ k, y k‖ = componentNorm (fun I _ => ∑ k, term k I) x := by
    rw [PiLp.norm_eq_of_L2, componentNorm]
    congr 1
    apply Finset.sum_congr rfl
    intro I _
    rw [show (∑ k, y k) I = ∑ k, term k I by
      rw [WithLp.ofLp_sum, Finset.sum_apply]]
  calc
    _ = ‖∑ k, y k‖ := sqsum.symm
    _ ≤ ∑ k, ‖y k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (n+1), componentNorm a x * componentNorm u x :=
      Finset.sum_le_sum fun k _ => bound k
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The first coefficient derivatives are the actual coordinate derivatives of
the field of linear maps on three-dimensional Euclidean space. -/
theorem ordered_spatial_first_coefficient_bound {n : ℕ} (a : Space → E →L[ℝ] F)
    (u : (Fin n → Fin 3) → Space → E) (x : Space) :
    let da (i : Fin 3) (z : Space) := fderiv ℝ a z (EuclideanSpace.single i 1)
    componentNorm (fun (I : Fin (n+1) → Fin 3) z =>
      ∑ k : Fin (n+1), da (I k) z (u (k.removeNth I) z)) x ≤
        ((n:ℝ)+1) * (Real.sqrt 3 * ‖fderiv ℝ a x‖) * componentNorm u x := by
  intro da
  have one (i : Fin 3) : ‖EuclideanSpace.single i (1:ℝ)‖ = 1 := by simp
  have H : componentNorm da x ≤ Real.sqrt 3 * ‖fderiv ℝ a x‖ := by
    unfold componentNorm
    calc
      _ ≤ Real.sqrt (∑ _i : Fin 3, ‖fderiv ℝ a x‖^2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro i _
        have h := (fderiv ℝ a x).le_opNorm (EuclideanSpace.single i 1)
        rw [one i, mul_one] at h
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        have sq : Real.sqrt (‖fderiv ℝ a x‖^2) = ‖fderiv ℝ a x‖ :=
          Real.sqrt_sq (norm_nonneg (fderiv ℝ a x))
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3), sq]
  exact (ordered_first_coefficient_bound da u x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity)) (componentNorm_nonneg u x))

end ChaplyginBlowup.Acoustic
