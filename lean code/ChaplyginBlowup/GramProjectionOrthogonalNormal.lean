import ChaplyginBlowup.GramProjection

/-! The Gram projection onto the actual transverse frame image is the
orthogonal projection along the transported normal. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Variational

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 4500000 in
theorem gramProjection_eq_sub_normal
    (Q : E →L[ℝ] F) (hUnit : IsUnit (gramOperator Q))
    (m : F) (hm : m ≠ 0) (hRange : Set.range Q = {x : F | ⟪m,x⟫ = 0})
    (x : F) :
    gramProjection Q x = x-(⟪m,x⟫/‖m‖^2) • m := by
  let y := gramProjection Q x
  let a := ⟪m,x⟫/‖m‖^2
  let p := x-a • m
  have hy : ⟪m,y⟫ = 0 := by
    have hs : y ∈ Set.range Q := ⟨Ring.inverse (gramOperator Q) (Q.adjoint x),rfl⟩
    rw [hRange] at hs
    exact hs
  have hp : ⟪m,p⟫ = 0 := by
    dsimp only [p,a]
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hm)),sub_self]
  let d := p-y
  have hd : ⟪m,d⟫ = 0 := by simp only [d,inner_sub_right,hp,hy,sub_self]
  have hMem : d ∈ Set.range Q := hRange.symm ▸ hd
  obtain ⟨v,hv⟩ := hMem
  have hOrth := sub_gramProjection_inner_range_eq_zero Q hUnit x v
  change ⟪x-y,Q v⟫ = 0 at hOrth
  rw [hv,show x-y = d+a • m by dsimp only [d,p]; abel,
    inner_add_left,real_inner_smul_left,hd,mul_zero,add_zero] at hOrth
  have hZero : d = 0 := by
    rw [real_inner_self_eq_norm_sq,pow_eq_zero_iff (by decide),norm_eq_zero] at hOrth
    exact hOrth
  exact (sub_eq_zero.mp hZero).symm

end ChaplyginBlowup.Variational
