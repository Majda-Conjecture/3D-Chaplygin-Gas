import ChaplyginBlowup.AcousticFluxDerivatives
import Mathlib.Analysis.Normed.Operator.Prod

/-! The physical radial envelope controls the derivatives of the two
bundled acoustic fluxes with a constant fixed by the sound-speed range. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem scalarFluxMap_slice_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : X → ℝ} {v : X → Space} {x : X}
    (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x) (d : X) :
    fderiv ℝ (fun y => scalarFluxMap (c y) (v y)) x d =
      (fderiv ℝ (fun y => (c y)^3) x d) • fst ℝ ℝ Space -
        (innerSL ℝ (fderiv ℝ v x d)).comp (snd ℝ ℝ Space) := by
  let P := fst ℝ ℝ Space
  let Q := snd ℝ ℝ Space
  let L := (compL ℝ (ℝ × Space) Space ℝ).flip Q
  have h₁ := (hc.pow 3).hasFDerivAt.smul_const P
  have h₂ := L.hasFDerivAt.comp x ((innerSL ℝ (E := Space)).hasFDerivAt.comp x hv.hasFDerivAt)
  have hD := h₁.sub h₂
  change HasFDerivAt (fun y => scalarFluxMap (c y) (v y)) _ x at hD
  rw [hD.fderiv] <;> rfl

theorem vectorFluxMap_slice_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : X → ℝ} {v : X → Space} {x : X}
    (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x) (hPos : c x ≠ 0) (d : X) :
    fderiv ℝ (fun y => vectorFluxMap (c y) (v y)) x d =
      (fderiv ℝ (fun y => (c y)⁻¹) x d) • snd ℝ ℝ Space -
        (fst ℝ ℝ Space).smulRight (fderiv ℝ v x d) := by
  let P := fst ℝ ℝ Space
  let Q := snd ℝ ℝ Space
  let M := smulRightL ℝ (ℝ × Space) Space P
  have h₁ := (hc.inv hPos).hasFDerivAt.smul_const Q
  have h₂ := M.hasFDerivAt.comp x hv.hasFDerivAt
  have hD := h₁.sub h₂
  change HasFDerivAt (fun y => vectorFluxMap (c y) (v y)) _ x at hD
  rw [hD.fderiv] <;> rfl

set_option maxHeartbeats 4200000 in
theorem scalarFluxMap_slice_fderiv_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : X → ℝ} {v : X → Space} {x : X}
    (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x) :
    ‖fderiv ℝ (fun y => scalarFluxMap (c y) (v y)) x‖ ≤
      ‖fderiv ℝ (fun y => (c y)^3) x‖ + ‖fderiv ℝ v x‖ := by
  let C (y : X) := c y^3
  apply opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro d
  rw [scalarFluxMap_slice_fderiv hc hv d,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_fst_le (𝕜 := ℝ) (E := ℝ) (F := Space))
      (norm_nonneg _)).trans_eq (mul_one _) |>.trans ((fderiv ℝ C x).le_opNorm d)
  · refine (opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact (mul_le_mul_of_nonneg_left (norm_snd_le (𝕜 := ℝ) (E := ℝ) (F := Space))
      (norm_nonneg _)).trans_eq (mul_one _) |>.trans ((fderiv ℝ v x).le_opNorm d)

set_option maxHeartbeats 4200000 in
theorem vectorFluxMap_slice_fderiv_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : X → ℝ} {v : X → Space} {x : X}
    (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x) (hPos : c x ≠ 0) :
    ‖fderiv ℝ (fun y => vectorFluxMap (c y) (v y)) x‖ ≤
      ‖fderiv ℝ (fun y => (c y)⁻¹) x‖ + ‖fderiv ℝ v x‖ := by
  let C (y : X) := (c y)⁻¹
  apply opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro d
  rw [vectorFluxMap_slice_fderiv hc hv hPos d,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_snd_le (𝕜 := ℝ) (E := ℝ) (F := Space))
      (norm_nonneg _)).trans_eq (mul_one _) |>.trans ((fderiv ℝ C x).le_opNorm d)
  · rw [norm_smulRight_apply]
    exact (mul_le_mul_of_nonneg_right (norm_fst_le (𝕜 := ℝ) (E := ℝ) (F := Space))
      (norm_nonneg _)).trans_eq (one_mul _) |>.trans ((fderiv ℝ v x).le_opNorm d)

set_option maxHeartbeats 5800000 in
theorem acousticFluxMap_radial_fderiv_bound {c : Space → ℝ} {v : Space → Space} {x : Space}
    (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x) {a b B : ℝ}
    (ha : 0 < a) (hc₀ : a ≤ c x) (hc₁ : c x ≤ b)
    (hC : ‖fderiv ℝ c x‖ ≤ B) (hV : ‖fderiv ℝ v x‖ ≤ B) :
    let K := (a^2)⁻¹+3*b^2+1
    ‖fderiv ℝ (fun y => scalarFluxMap (c y) (v y)) x‖ ≤ K*B ∧
      ‖fderiv ℝ (fun y => vectorFluxMap (c y) (v y)) x‖ ≤ K*B := by
  intro K
  have hcpos := ha.trans_le hc₀
  have hB : 0 ≤ B := (norm_nonneg _).trans hC
  have hA : 0 ≤ (a^2)⁻¹ := by positivity
  have hCube : ‖fderiv ℝ (fun y => (c y)^3) x‖ ≤ (3*b^2)*B := by
    rw [fderiv_fun_pow 3 hc,norm_smul]
    simp only [Nat.reduceSub,nsmul_eq_mul,Nat.cast_ofNat,Real.norm_of_nonneg (by positivity : 0 ≤ 3*(c x)^2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcpos.le hc₁ 2) (by norm_num)) hC
      (norm_nonneg _) (by positivity)
  have hInv : ‖fderiv ℝ (fun y => (c y)⁻¹) x‖ ≤ (a^2)⁻¹*B := by
    have hd : fderiv ℝ (fun y => (c y)⁻¹) x = -((c x)^2)⁻¹ • fderiv ℝ c x :=
      ((hasDerivAt_inv hcpos.ne').comp_hasFDerivAt x hc.hasFDerivAt).fderiv
    rw [hd,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ ((c x)^2)⁻¹)]
    exact mul_le_mul ((inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_left₀ ha.le hc₀ 2))
      hC (norm_nonneg _) hA
  refine ⟨(scalarFluxMap_slice_fderiv_norm_le hc hv).trans ((add_le_add hCube hV).trans ?_),
    (vectorFluxMap_slice_fderiv_norm_le hc hv hcpos.ne').trans ((add_le_add hInv hV).trans ?_)⟩
  · have h := mul_nonneg hA hB
    dsimp only [K]
    nlinarith only [h]
  · have h := mul_nonneg (sq_nonneg b) hB
    dsimp only [K]
    nlinarith only [h]

end ChaplyginBlowup.Acoustic
