import ChaplyginBlowup.SeedRadialBaseCutoff
import Mathlib.Analysis.Calculus.MeanValue

/-! The sign of the acoustic packet source is preserved by uniform
perturbations of the two rays and the true velocity gradient. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Seed

theorem baseMatrix_norm_le {X : ℝ} (hX : 1 ≤ X) : ‖baseMatrix X‖ ≤ 2 := by
  let a := (X^2)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (sq_nonneg X)
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hX)
  have hN : ‖(!₂[1,0,a] : Space)‖ ≤ 2 := by
    apply (sq_le_sq₀ (norm_nonneg (!₂[1,0,a] : Space)) (by norm_num : (0:ℝ) ≤ 2)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    have h := pow_le_pow_left₀ ha ha₁ 2
    norm_num [Fin.sum_univ_three]
    change 1+a^2 ≤ 4
    nlinarith only [h]
  apply (baseMatrix X).opNorm_le_bound (by norm_num)
  intro x
  rw [base_apply,norm_smul]
  calc
    _ ≤ ‖x 1‖*2 := mul_le_mul_of_nonneg_left hN (norm_nonneg _)
    _ ≤ ‖x‖*2 := mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x 1) (by norm_num)
    _ = _ := mul_comm ..

theorem seed_ray_orientation_positive {X : ℝ} (hX : 1 ≤ X)
    (A : Space →L[ℝ] Space) (m u : Space)
    (hA : ‖A-baseMatrix X‖ ≤ 1/32)
    (hm : ‖m-axis 0‖ ≤ 1/32) (hu : ‖u-axis 1‖ ≤ 1/32) :
    (1:ℝ)/2 ≤ ⟪m,A u⟫_ℝ := by
  let B := baseMatrix X
  let e := axis 0
  let f := axis 1
  have hB : ‖B‖ ≤ 2 := baseMatrix_norm_le hX
  have he : ‖e‖ = 1 := by simp [e,axis]
  have hf : ‖f‖ = 1 := by simp [f,axis]
  have hAt : ‖A‖ ≤ 3 := calc
    ‖A‖ = ‖(A-B)+B‖ := by rw [sub_add_cancel]
    _ ≤ ‖A-B‖+‖B‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [hA,hB]
  have hut : ‖u‖ ≤ 2 := calc
    ‖u‖ = ‖(u-f)+f‖ := by rw [sub_add_cancel]
    _ ≤ ‖u-f‖+‖f‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [hu,hf]
  have hBase : ⟪e,B f⟫_ℝ = 1 := by
    simp [B,e,f,base_apply,axis,EuclideanSpace.inner_single_left]
  have h₁ : ‖⟪m-e,A u⟫_ℝ‖ ≤ (1/32:ℝ)*3*2 := by
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    have huA : ‖A u‖ ≤ 3*2 := (A.le_opNorm _).trans (mul_le_mul hAt hut (norm_nonneg _) (by norm_num))
    exact (mul_le_mul hm huA (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have h₂ : ‖⟪e,(A-B) u⟫_ℝ‖ ≤ (1/32:ℝ)*2 := by
    calc
      _ ≤ ‖e‖*‖(A-B) u‖ := norm_inner_le_norm (𝕜 := ℝ) _ _
      _ ≤ _ := by
        rw [he,one_mul]
        exact ((A-B).le_opNorm _).trans (mul_le_mul hA hut (norm_nonneg _) (by norm_num))
  have h₃ : ‖⟪e,B (u-f)⟫_ℝ‖ ≤ 2*(1/32:ℝ) := by
    calc
      _ ≤ ‖e‖*‖B (u-f)‖ := norm_inner_le_norm (𝕜 := ℝ) _ _
      _ ≤ _ := by
        rw [he,one_mul]
        exact (B.le_opNorm _).trans (mul_le_mul hB hu (norm_nonneg _) (by norm_num))
  have hIdentity : ⟪m,A u⟫_ℝ-1 = ⟪m-e,A u⟫_ℝ+⟪e,(A-B) u⟫_ℝ+⟪e,B (u-f)⟫_ℝ := by
    simp only [inner_sub_left,sub_apply,inner_sub_right,map_sub,hBase]
    ring
  have hError : ‖⟪m,A u⟫_ℝ-1‖ ≤ 5/16 := by
    rw [hIdentity]
    let a : ℝ := ⟪m-e,A u⟫_ℝ
    let b : ℝ := ⟪e,(A-B) u⟫_ℝ
    let c : ℝ := ⟪e,B (u-f)⟫_ℝ
    change ‖a+b+c‖ ≤ _
    calc
      _ ≤ ‖a+b‖+‖c‖ := norm_add_le (a+b) c
      _ ≤ ‖a‖+‖b‖+‖c‖ := add_le_add (norm_add_le a b) le_rfl
      _ ≤ (1/32:ℝ)*3*2+(1/32)*2+2*(1/32) := add_le_add (add_le_add h₁ h₂) h₃
      _ = _ := by norm_num
  rw [Real.norm_eq_abs] at hError
  linarith only [(abs_le.mp hError).1]

theorem slowSeedJacobian_close_to_base {X μ τ T K : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (v : ℝ → Space → Space) (hInit : v 0 = μ • seedBaseField X)
    (ht : μ⁻¹*τ ∈ Icc 0 T) (hV : ∀ t ∈ Icc 0 T, Differentiable ℝ (v t))
    (hDiff : Differentiable ℝ (fderiv ℝ (v 0)))
    (hDx : ∀ y, ‖fderiv ℝ (fderiv ℝ (v 0)) y‖ ≤ K*μ)
    (hDt : ∀ t ∈ Icc 0 T, ∀ y, ‖fderiv ℝ (v t) y-fderiv ℝ (v 0) y‖ ≤ K*μ^2*t)
    (x : Space) :
    ‖fderiv ℝ (fun y => μ⁻¹ • v (μ⁻¹*τ) y) x-baseMatrix X‖ ≤ K*(τ+‖x‖) := by
  let t := μ⁻¹*τ
  let B := baseMatrix X
  let D (s : ℝ) (y : Space) := fderiv ℝ (v s) y
  have hB : D 0 0 = μ • B := by
    rw [show D 0 0 = fderiv ℝ (v 0) 0 from rfl,hInit,
      fderiv_const_smul ((seedBaseField_contDiff X).differentiable (by simp) 0),
      (seedBaseField_center X).1]
  have hS : ‖D 0 x-D 0 0‖ ≤ (K*μ)*‖x‖ := by
    simpa only [sub_zero] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hDiff y) (fun y _ => hDx y) (convex_univ : Convex ℝ (univ : Set Space))
      (mem_univ (0:Space)) (mem_univ x)
  have hT : ‖D t x-D 0 x‖ ≤ K*μ^2*t := hDt t ht x
  change ‖fderiv ℝ (μ⁻¹ • v t) x-B‖ ≤ _
  rw [fderiv_const_smul (hV t ht x)]
  change ‖μ⁻¹ • D t x-B‖ ≤ _
  have he : μ⁻¹ • D 0 0 = B := by rw [hB,smul_smul,inv_mul_cancel₀ hμ.ne',one_smul]
  have hScale : μ⁻¹ • (D t x-D 0 0) = μ⁻¹ • D t x-μ⁻¹ • D 0 0 :=
    smul_sub μ⁻¹ (D t x) (D 0 0)
  rw [← he,← hScale,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  have hSplit : D t x-D 0 0 = (D t x-D 0 x)+(D 0 x-D 0 0) := by abel
  rw [hSplit]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hT hS)) (inv_nonneg.mpr hμ.le)).trans_eq ?_
  dsimp only [t]
  field_simp [hμ.ne'] <;> ring

end ChaplyginBlowup.Seed
