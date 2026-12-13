import ChaplyginBlowup.CompactSmoothHomogeneousAgmon
import ChaplyginBlowup.SmoothBilinearSobolev
import ChaplyginBlowup.NewtonianPoisson

/-! The physical sound-speed perturbation uses the homogeneous Agmon
bound with its true first and second spatial derivatives. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap Finset InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Newtonian Acoustic Sobolev

set_option maxHeartbeats 9100000 in
theorem soundSpeed_homogeneousAgmon_of_gradient {c : Space → ℝ}
    (hc : ContDiff ℝ ∞ c) (hSupp : HasCompactSupport (fun x => c x-1))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hGradient : MemLp (gradient c) 2 (volume : Measure Space))
    (hGradientNorm : lpNorm (gradient c) 2 volume ≤ A)
    (hHessian : ∀ i : Fin 3, let D := orderedDerivative [axis i] (gradient c)
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ B) (x : Space) :
    ‖c x-1‖ ≤ 6*Real.sqrt agmonSphereCost*Real.sqrt (A*B) := by
  let f : SpatialTest ℝ := ⟨fun y => c y-1,hc.sub contDiff_const,hSupp,fun _ _ => trivial⟩
  let P (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hP (i : Fin 3) : ‖P i‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun y =>
    (PiLp.norm_apply_le y i).trans_eq (one_mul _).symm
  have hS : ContDiff ℝ ∞ (gradient c) :=
    (toDual ℝ Space).symm.contDiff.comp (hc.fderiv_right (by simp))
  have hD (i : Fin 3) : orderedDerivative [axis i] (f : Space → ℝ) = P i ∘ gradient c := by
    funext y
    change fderiv ℝ (fun z => c z-1) y (axis i) = (gradient c y) i
    rw [fderiv_sub_const, ← inner_gradient_left, inner_axis]
  have hNorm (l : List Space) (hMem : MemLp (orderedDerivative l (f : Space → ℝ)) 2
      (volume : Measure Space)) :
      ‖spatialTestL2 (spatialTestJet f l)‖ = lpNorm (orderedDerivative l (f : Space → ℝ)) 2 volume := by
    have he := spatialTestL2_ae (spatialTestJet f l)
    rw [spatialTestJet_coe f l] at he
    rw [Lp.norm_def, eLpNorm_congr_ae he, toReal_eLpNorm hMem.1]
  have hWord₁ (i : Fin 3) : ‖spatialTestL2 (spatialTestJet f [axis i])‖ ≤ A := by
    have h := orderedDerivative_linearLp (P i) hS [] hGradient
    have hM : MemLp (orderedDerivative [axis i] (f : Space → ℝ)) 2 (volume : Measure Space) := by
      rw [hD]
      exact h.1
    rw [hNorm _ hM,hD]
    exact h.2.trans ((mul_le_mul (hP i) hGradientNorm lpNorm_nonneg zero_le_one).trans_eq (one_mul A))
  have hWord₂ (i j : Fin 3) : ‖spatialTestL2 (spatialTestJet f [axis i,axis j])‖ ≤ B := by
    have h := orderedDerivative_linearLp (P j) hS [axis i] (hHessian i).1
    have he : orderedDerivative [axis i,axis j] (f : Space → ℝ) =
        orderedDerivative [axis i] (P j ∘ gradient c) := by
      change directional (axis i) (orderedDerivative [axis j] (f : Space → ℝ)) =
        directional (axis i) (P j ∘ gradient c)
      rw [hD j]
    have hM : MemLp (orderedDerivative [axis i,axis j] (f : Space → ℝ)) 2 (volume : Measure Space) := by
      rw [he]
      exact h.1
    rw [hNorm _ hM,he]
    exact h.2.trans ((mul_le_mul (hP j) (hHessian i).2 lpNorm_nonneg zero_le_one).trans_eq (one_mul B))
  let Q (k : ℕ) := ∑ W : Fin k → Fin 3,
    ‖spatialTestL2 (spatialTestJet f (List.ofFn (fun j => axis (W j))))‖^2
  have h₁ : Real.sqrt (Q 1) ≤ 3*A := by
    apply (Real.sqrt_le_left (mul_nonneg (by norm_num) hA)).mpr
    calc
      _ ≤ ∑ _ : Fin 1 → Fin 3, A^2 := by
        apply sum_le_sum
        intro W _
        have h := hWord₁ (W 0)
        have he : List.ofFn (fun j => axis (W j)) = [axis (W 0)] := by simp [List.ofFn_succ]
        rw [he]
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ _ := by simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
        Nat.pow_one,nsmul_eq_mul,Nat.cast_ofNat]; nlinarith only [sq_nonneg A]
  have h₂ : Real.sqrt (Q 2) ≤ 3*B := by
    apply (Real.sqrt_le_left (mul_nonneg (by norm_num) hB)).mpr
    calc
      _ ≤ ∑ _ : Fin 2 → Fin 3, B^2 := by
        apply sum_le_sum
        intro W _
        have h := hWord₂ (W 0) (W 1)
        have he : List.ofFn (fun j => axis (W j)) = [axis (W 0),axis (W 1)] := by simp [List.ofFn_succ]
        rw [he]
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]; ring
  have h := compactSmooth_real_homogeneousAgmon f x
  change ‖c x-1‖ ≤ 2*Real.sqrt agmonSphereCost*Real.sqrt (Real.sqrt (Q 1)*Real.sqrt (Q 2)) at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hA)))
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _))).trans_eq ?_)
  rw [show (3*A)*(3*B) = 9*(A*B) by ring,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9)]
  norm_num
  ring

end ChaplyginBlowup.Seed
