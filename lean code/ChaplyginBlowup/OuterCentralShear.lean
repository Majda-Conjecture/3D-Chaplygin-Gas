import ChaplyginBlowup.NewtonianPoisson
import ChaplyginBlowup.Vorticity

/-! An orthonormal rank-one shear contributes exactly its height to
the central curl, with a fixed operator-norm cost for the two errors. -/

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup

private theorem linearCurl_add (A B : Space →L[ℝ] Space) :
    curl ((A+B : Space →L[ℝ] Space) : Space → Space) 0 = curl A 0+curl B 0 := by
  simp only [curl,ContinuousLinearMap.fderiv]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [add_apply,PiLp.add_apply] <;> ring

private theorem linearCurl_smul (a : ℝ) (A : Space →L[ℝ] Space) :
    curl ((a • A : Space →L[ℝ] Space) : Space → Space) 0 = a • curl A 0 := by
  simp only [curl,ContinuousLinearMap.fderiv]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [smul_apply,PiLp.smul_apply,smul_eq_mul] <;> ring

theorem linearCurl_norm_le (A : Space →L[ℝ] Space) : ‖curl A 0‖ ≤ 4*‖A‖ := by
  have hA (i j : Fin 3) : ‖A (axis i) j‖ ≤ ‖A‖ := by
    apply (PiLp.norm_apply_le (A (axis i)) j).trans
    simpa only [show ‖axis i‖ = 1 by simp [axis,PiLp.norm_single],mul_one] using
      A.le_opNorm (axis i)
  have hC (i : Fin 3) : ‖curl A 0 i‖ ≤ 2*‖A‖ := by
    have hk (j k : Fin 3) : ‖A (axis j) k-A (axis k) j‖ ≤ 2*‖A‖ :=
      (norm_sub_le _ _).trans ((add_le_add (hA j k) (hA k j)).trans_eq (two_mul _).symm)
    rw [curl,A.fderiv]
    fin_cases i
    · exact hk 1 2
    · exact hk 2 0
    · exact hk 0 1
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, (2*‖A‖)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hC i) 2
    _ ≤ _ := by
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg ‖A‖]

theorem linearCurl_norm_orthonormal_shear (p q : Space)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (horth : ⟪p,q⟫ = 0) :
    ‖curl ((innerSL ℝ p).smulRight q) 0‖ = 1 := by
  let A := (innerSL ℝ p).smulRight q
  have hEq : ‖curl A 0‖^2+⟪p,q⟫^2 = ‖p‖^2*‖q‖^2 := by
    have ha (i j : Fin 3) : A (axis i) j = p i*q j := by
      simp only [A,smulRight_apply,innerSL_apply_apply,Newtonian.inner_axis,PiLp.smul_apply,smul_eq_mul]
    have hc : ‖curl A 0‖^2 = (p 1*q 2-p 2*q 1)^2+
        (p 2*q 0-p 0*q 2)^2+(p 0*q 1-p 1*q 0)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,curl,A.fderiv]
      change (A (axis 1) 2-A (axis 2) 1)^2+
          (A (axis 2) 0-A (axis 0) 2)^2+(A (axis 0) 1-A (axis 1) 0)^2 = _
      simp only [ha]
    rw [hc,PiLp.inner_apply,EuclideanSpace.real_norm_sq_eq p,EuclideanSpace.real_norm_sq_eq q]
    simp only [Real.inner_apply,Fin.sum_univ_three]
    ring
  rw [hp,hq,horth,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,one_pow,mul_one] at hEq
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    (by simpa only [one_pow] using hEq)

theorem outer_curl_lowerBound_of_rankOne {v : Space → Space} {μ a : ℝ} (hμ : 0 ≤ μ)
    (ha : 0 ≤ a) (p q : Space) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (horth : ⟪p,q⟫ = 0)
    (B E : Space →L[ℝ] Space)
    (hV : fderiv ℝ v 0 = μ • (B+a • (innerSL ℝ p).smulRight q+E)) :
    μ*(a-4*‖B‖-4*‖E‖) ≤ ‖curl v 0‖ := by
  let A := (innerSL ℝ p).smulRight q
  let R := curl B 0+curl E 0
  let Q := a • curl A 0
  have hC : curl v 0 = μ • (R+Q) := by
    have he : curl v 0 = curl (μ • (B+a • A+E) : Space →L[ℝ] Space) 0 := by
      simp only [curl,ContinuousLinearMap.fderiv,hV,A]
    rw [he,linearCurl_smul,linearCurl_add,linearCurl_add,linearCurl_smul]
    change μ • (curl B 0+Q+curl E 0) = μ • (R+Q)
    congr 1
    dsimp only [R]
    abel
  have hQ : ‖Q‖ = a := by
    change ‖a • curl A 0‖ = a
    rw [norm_smul,Real.norm_of_nonneg ha,show ‖curl A 0‖ = 1 from
      linearCurl_norm_orthonormal_shear p q hp hq horth,mul_one]
  have hR : ‖R‖ ≤ 4*‖B‖+4*‖E‖ :=
    (norm_add_le _ _).trans (add_le_add (linearCurl_norm_le B) (linearCurl_norm_le E))
  have hL := norm_sub_le (R+Q) R
  rw [add_sub_cancel_left,hQ] at hL
  rw [hC,norm_smul,Real.norm_of_nonneg hμ]
  apply mul_le_mul_of_nonneg_left _ hμ
  linarith only [hL,hR]

end ChaplyginBlowup
