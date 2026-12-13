import ChaplyginBlowup.AcousticWeakLocalization
import ChaplyginBlowup.AcousticLinearConjugation

/-! Undoing the spatial conjugation in the scalar mass equation is
valid on actual weak solutions by changing the compact test function. -/

noncomputable section

open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem conjugatingWeight_neg_eq_inv (a R : ℝ) (x : Space) :
    conjugatingWeight (-a) R x = (conjugatingWeight a R x)⁻¹ := by
  unfold conjugatingWeight
  rw [neg_div,Real.rpow_neg (by positivity : (0:ℝ) ≤ 1+‖x‖^2/R^2)]

theorem conjugatingLogGradient_neg (a : ℝ) {R : ℝ} (hR : 0 < R) (x : Space) :
    conjugatingLogGradient (-a) R x = -conjugatingLogGradient a R x := by
  unfold conjugatingLogGradient
  rw [conjugatingWeight_log_gradient (-a) hR,conjugatingWeight_log_gradient a hR,neg_div,neg_smul]

set_option maxHeartbeats 7800000 in
theorem weak_massBalance_unconjugate {I : Set ℝ} (a : ℝ) {R : ℝ} (hR : 0 < R)
    {p c G : SpaceTime → ℝ} {v W : SpaceTime → Space} :
    let χ := conjugatingWeight a R
    let g := conjugatingLogGradient a R
    let b (z : SpaceTime) := ⟪v z,g z.2⟫
    WeakBalanceOn I p (fun z => vectorFlux (c z) (v z) (W z) (p z))
      (fun z => χ z.2*G z+b z*p z-(c z)⁻¹*⟪g z.2,W z⟫) →
    WeakBalanceOn I (fun z => (χ z.2)⁻¹*p z)
      (fun z => vectorFlux (c z) (v z) ((χ z.2)⁻¹ • W z) ((χ z.2)⁻¹*p z)) G := by
  intro χ g b h
  have hχ (x : Space) : χ x ≠ 0 := (conjugatingWeight_pos a R x).ne'
  have hInv : ContDiff ℝ ∞ (fun x => (χ x)⁻¹) :=
    (conjugatingWeight_contDiff a R).inv hχ
  have hχ' : (fun x => (χ x)⁻¹) = conjugatingWeight (-a) R := by
    funext x
    exact (conjugatingWeight_neg_eq_inv a R x).symm
  have hGrad (x : Space) : gradient (fun y => (χ y)⁻¹) x = -(χ x)⁻¹ • g x := by
    apply ext_inner_right ℝ
    intro d
    rw [hχ',inner_gradient_left,conjugatingWeight_fderiv_apply,conjugatingLogGradient_neg a hR,
      inner_neg_left,real_inner_smul_left,
      ← congrFun hχ' x]
    ring
  have eFlux : (fun z => (χ z.2)⁻¹ • vectorFlux (c z) (v z) (W z) (p z)) =
      fun z => vectorFlux (c z) (v z) ((χ z.2)⁻¹ • W z) ((χ z.2)⁻¹*p z) := by
    funext z
    simp only [vectorFlux,smul_sub,smul_smul]
    rw [mul_comm ((χ z.2)⁻¹) ((c z)⁻¹)]
  have eSource : (fun z => (χ z.2)⁻¹*(χ z.2*G z+b z*p z-(c z)⁻¹*⟪g z.2,W z⟫) -
      ⟪gradient (fun y => (χ y)⁻¹) z.2,vectorFlux (c z) (v z) (W z) (p z)⟫) = G := by
    funext z
    rw [hGrad]
    simp only [vectorFlux,inner_sub_right,real_inner_smul_left,real_inner_smul_right,b]
    rw [real_inner_comm (g z.2) (v z)]
    rw [mul_sub,mul_add,show (χ z.2)⁻¹*(χ z.2*G z) = G z by
      rw [← mul_assoc,inv_mul_cancel₀ (hχ z.2),one_mul]]
    ring
  have hw := h.cut hInv
  rw [eFlux,eSource] at hw
  exact hw

end ChaplyginBlowup.Acoustic
