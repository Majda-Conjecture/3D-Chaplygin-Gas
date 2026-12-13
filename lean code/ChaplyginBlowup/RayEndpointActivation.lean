import ChaplyginBlowup.RayHistoryBoundaryForm
import ChaplyginBlowup.Ray

/-! Use the two transverse coordinates of the genuine endpoint action
to select and normalize the next amplitude. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

set_option maxHeartbeats 9200000 in
theorem exists_endpoint_activation_from_action {P : Submodule ℝ Space}
    (V : P →ₗ[ℝ] Space) (M R : Space →L[ℝ] Space) (p q : P)
    {h C : ℝ} (hh : 0 < h) (hC : 1 ≤ C)
    (hp : ‖(p : Space)‖ = 1) (hq : ‖(q : Space)‖ = 1)
    (hpq : ⟪(p : Space),(q : Space)⟫ = 0)
    (hSym : ∀ x y : P, ⟪V x,(y : Space)⟫ = ⟪V y,(x : Space)⟫)
    (hForm : ∀ x : P, 0 ≤ ⟪V x,(x : Space)⟫ ∧
      ⟪V x,(x : Space)⟫ ≤ C*h*‖(x : Space)‖^2)
    (hShear : ∀ x : Space, M x = (h*⟪(p : Space),x⟫) • (q : Space)+R x)
    (hNeg : ⟪R (p : Space),(p : Space)⟫ < 0)
    (hSmall : ‖R‖ ≤ h/(16*(C+1))) :
    ∃ Y : P, ‖(Y : Space)‖ ≤ (8*(C+1)*(4*C*(C+1)+1))/h ∧
      ⟪V Y-M (Y : Space),(q : Space)⟫ = 1 ∧
      -(8*(C+1)^2) ≤ ⟪V Y-M (Y : Space),(p : Space)⟫ ∧
      ⟪V Y-M (Y : Space),(p : Space)⟫ ≤ 0 := by
  let a := ⟪V p,(p : Space)⟫/h
  let b := ⟪V p,(q : Space)⟫/h
  let d := ⟪V q,(q : Space)⟫/h
  let pp := ⟪R (p : Space),(p : Space)⟫/h
  let pq := ⟪R (q : Space),(p : Space)⟫/h
  let qp := ⟪R (p : Space),(q : Space)⟫/h
  let qq := ⟪R (q : Space),(q : Space)⟫/h
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have ha : a ≤ C := (div_le_iff₀ hh).2 (by simpa only [hp,one_pow,mul_one] using (hForm p).2)
  have hd : d ≤ C := (div_le_iff₀ hh).2 (by simpa only [hq,one_pow,mul_one] using (hForm q).2)
  have hQuadratic (x y : ℝ) : 0 ≤ a*x^2+2*b*x*y+d*y^2 := by
    have hqf := div_nonneg (hForm (x • p+y • q)).1 hh.le
    have he : ⟪V (x • p+y • q),((x • p+y • q : P) : Space)⟫/h =
        a*x^2+2*b*x*y+d*y^2 := by
      rw [show ((x • p+y • q : P) : Space) = x • (p : Space)+y • (q : Space) from rfl]
      simp only [map_add,map_smul,inner_add_left,inner_add_right,
        real_inner_smul_left,real_inner_smul_right,hSym q p]
      dsimp only [a,b,d]
      ring
    exact he ▸ hqf
  obtain ⟨ha₀,hd₀,hDet⟩ := activationEndpoint_det_nonneg hQuadratic
  have hb : |b| ≤ C :=
    (sq_le_sq₀ (abs_nonneg b) hC₀).1 (by
      rw [sq_abs,pow_two C]
      exact hDet.trans (mul_le_mul ha hd hd₀ hC₀))
  have hR (x y : P) (hx : ‖(x : Space)‖ = 1) (hy : ‖(y : Space)‖ = 1) :
      |⟪R (x : Space),(y : Space)⟫/h| ≤ 1/(16*(C+1)) := by
    rw [abs_div,abs_of_pos hh]
    apply (div_le_iff₀ hh).2
    calc
      _ ≤ ‖R (x : Space)‖*‖(y : Space)‖ := abs_real_inner_le_norm _ _
      _ ≤ (h/(16*(C+1)))*‖(x : Space)‖*‖(y : Space)‖ :=
        mul_le_mul_of_nonneg_right (R.le_of_opNorm_le hSmall _) (norm_nonneg _)
      _ = _ := by rw [hx,hy,mul_one,mul_one,div_eq_mul_inv,div_eq_mul_inv,one_mul,mul_comm]
  obtain ⟨x,y,hXY,hpl,hpu,hql⟩ := exists_activation_coordinates hC ha₀ ha hd₀ hd hb hDet
    (div_neg_of_neg_of_pos hNeg hh) (hR p p hp hp) (hR q p hq hp) (hR p q hp hq) (hR q q hq hq)
  let U : P →ₗ[ℝ] Space := V-M.toLinearMap.comp P.subtype
  let Y₀ : P := h⁻¹ • (x • p+y • q)
  have hpp' : ⟪(p : Space),(p : Space)⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hp,one_pow]
  have hqq' : ⟪(q : Space),(q : Space)⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hq,one_pow]
  have hqp : ⟪(q : Space),(p : Space)⟫ = 0 := (real_inner_comm _ _).trans hpq
  have hppU : ⟪U p,(p : Space)⟫ = h*(a-pp) := by
    change ⟪V p-M (p : Space),(p : Space)⟫ = _
    rw [hShear,inner_sub_left,inner_add_left,real_inner_smul_left,hqp,mul_zero,zero_add]
    dsimp only [a,pp]
    field_simp [hh.ne'] <;> ring
  have hpqU : ⟪U q,(p : Space)⟫ = h*(b-pq) := by
    change ⟪V q-M (q : Space),(p : Space)⟫ = _
    rw [hShear,inner_sub_left,inner_add_left,real_inner_smul_left,hSym q p,hqp,mul_zero,zero_add]
    dsimp only [b,pq]
    field_simp [hh.ne'] <;> ring
  have hqpU : ⟪U p,(q : Space)⟫ = h*(b-1-qp) := by
    change ⟪V p-M (p : Space),(q : Space)⟫ = _
    rw [hShear,inner_sub_left,inner_add_left,real_inner_smul_left,hpp',hqq',mul_one,mul_one]
    dsimp only [b,qp]
    field_simp [hh.ne'] <;> ring
  have hqqU : ⟪U q,(q : Space)⟫ = h*(d-qq) := by
    change ⟪V q-M (q : Space),(q : Space)⟫ = _
    rw [hShear,inner_sub_left,inner_add_left,real_inner_smul_left,hpq,mul_zero,zero_mul,zero_add]
    dsimp only [d,qq]
    field_simp [hh.ne'] <;> ring
  have hput : ⟪U Y₀,(p : Space)⟫ = (a-pp)*x+(b-pq)*y := by
    simp only [Y₀,map_smul,map_add,inner_add_left,real_inner_smul_left,hppU,hpqU]
    field_simp [hh.ne'] <;> ring
  have hqut : ⟪U Y₀,(q : Space)⟫ = (b-1-qp)*x+(d-qq)*y := by
    simp only [Y₀,map_smul,map_add,inner_add_left,real_inner_smul_left,hqpU,hqqU]
    field_simp [hh.ne'] <;> ring
  let k := ⟪U Y₀,(q : Space)⟫
  have hkl : 1/(8*(C+1)) ≤ k := by rwa [show k = _ from hqut]
  have hk : 0 < k := (by positivity : 0 < 1/(8*(C+1))).trans_le hkl
  have hkinv : k⁻¹ ≤ 8*(C+1) := by
    have he : 0 < 8*(C+1) := by positivity
    have h1 : (8*(C+1))⁻¹ ≤ k := by simpa only [one_div] using hkl
    exact ((inv_le_inv₀ hk (inv_pos.mpr he)).2 h1).trans_eq (inv_inv (8*(C+1)))
  have hY₀ : ‖(Y₀ : Space)‖ ≤ h⁻¹*(4*C*(C+1)+1) := by
    simp only [Y₀,Submodule.coe_smul,Submodule.coe_add,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
    exact (norm_add_le _ _).trans (by simpa only [norm_smul,Real.norm_eq_abs,hp,hq,mul_one] using hXY)
  let Y := k⁻¹ • Y₀
  have hPlo : -(C+1) ≤ ⟪U Y₀,(p : Space)⟫ := hput.symm ▸ hpl
  have hPhi : ⟪U Y₀,(p : Space)⟫ ≤ 0 := hput.symm ▸ hpu
  refine ⟨Y,?_,?_,?_,?_⟩
  · rw [show (Y : Space) = k⁻¹ • (Y₀ : Space) from rfl,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
    refine (mul_le_mul hkinv hY₀ (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv]
    ring
  · change ⟪U Y,(q : Space)⟫ = 1
    simp only [Y,map_smul,real_inner_smul_left,show ⟪U Y₀,(q : Space)⟫ = k from rfl,inv_mul_cancel₀ hk.ne']
  · change -(8*(C+1)^2) ≤ ⟪U Y,(p : Space)⟫
    rw [show Y = k⁻¹ • Y₀ from rfl,map_smul,real_inner_smul_left]
    have h := mul_le_mul_of_nonneg_right hkinv (by positivity : 0 ≤ C+1)
    nlinarith only [h,mul_le_mul_of_nonneg_left hPlo (inv_nonneg.mpr hk.le)]
  · change ⟪U Y,(p : Space)⟫ ≤ 0
    rw [show Y = k⁻¹ • Y₀ from rfl,map_smul,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hk.le) hPhi

end ChaplyginBlowup.Ray
