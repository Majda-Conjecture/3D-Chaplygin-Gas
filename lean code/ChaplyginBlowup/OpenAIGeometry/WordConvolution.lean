import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic

/-!
Adapted from Euler/EulerProof.lean and Euler/ParameterWordProduct.lean
at OpenAI/NavierStokesAndEuler revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
Copyright (c) 2026 OpenAI. MIT license, see ThirdParty/OpenAI-LICENSE.txt.
-/

noncomputable section

open Finset

namespace ChaplyginBlowup.OpenAIWord

def leibnizConvolution (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ range (n+1), (n.choose l : ℝ)*A l*B (n-l)

theorem leibnizConvolution_succ (A B : ℕ → ℝ) (n : ℕ) :
    leibnizConvolution A B (n+1) =
      leibnizConvolution A (fun k => B (k+1)) n+
      leibnizConvolution (fun k => A (k+1)) B n := by
  simp only [leibnizConvolution,mul_assoc]
  rw [Finset.sum_choose_succ_mul (fun l r => A l*B r) n]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hln : l ≤ n := by simpa using Finset.mem_range.mp hl
  rw [show n+1-l = n-l+1 by omega]

variable {ι : Type*} [Fintype ι]

theorem sum_convolution_right (A : ℕ → ℝ) (B : ι → ℕ → ℝ) (n : ℕ) :
    (∑ i, leibnizConvolution A (B i) n) = leibnizConvolution A (fun k => ∑ i, B i k) n := by
  simp only [leibnizConvolution]
  rw [sum_comm]
  exact sum_congr rfl (fun k _ => (mul_sum ..).symm)

theorem sum_convolution_left (A : ι → ℕ → ℝ) (B : ℕ → ℝ) (n : ℕ) :
    (∑ i, leibnizConvolution (A i) B n) = leibnizConvolution (fun k => ∑ i, A i k) B n := by
  simp only [leibnizConvolution]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_mul,← mul_sum]

end ChaplyginBlowup.OpenAIWord
