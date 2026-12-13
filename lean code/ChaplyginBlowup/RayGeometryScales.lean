import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The original physical time interval and tilt parameter supply the
short-interval and small-compression bounds in the ray argument. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Ray

set_option maxHeartbeats 6500000 in
theorem geometry_horizon_bounds {a ε β x Θ t₀ S : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hβ : 0 < β) (hβsmall : β ≤ 1/16) (hx : 2 ≤ x)
    (hΘ : 2+(Real.sqrt β)⁻¹+x/Real.sqrt β ≤ Θ)
    (hS : t₀+(ε/a)*(x/Real.sqrt β) ≤ S)
    (hShort : S ≤ t₀+(ε/a)*(x/Real.sqrt β)+(ε/a)*Θ⁻¹^60) :
    let σ := Real.sqrt β
    let target := x/σ
    let H := (S-t₀)/(ε/a)
    0 < σ ∧ σ ≤ 1/4 ∧ 0 < x⁻¹ ∧ x⁻¹ ≤ 1/2 ∧
    1 ≤ target ∧ target ≤ H ∧ H ≤ Θ ∧ H-target ≤ 1 ∧
    MapsTo (fun τ => t₀+(ε/a)*τ) (Icc 0 H) (Icc t₀ S) := by
  intro σ target H
  have hσ : 0 < σ := Real.sqrt_pos.2 hβ
  have hs : σ ≤ 1/4 := by
    apply (sq_le_sq₀ hσ.le (by norm_num : (0:ℝ) ≤ 1/4)).mp
    change Real.sqrt β ^ 2 ≤ (1/4:ℝ)^2
    rw [Real.sq_sqrt hβ.le]
    norm_num
    exact hβsmall
  have hx₀ : 0 < x := by linarith
  have hxi : x⁻¹ ≤ 1/2 := by
    have h := (inv_le_inv₀ hx₀ (by norm_num : (0:ℝ) < 2)).2 hx
    simpa only [one_div] using h
  have ht : 1 ≤ target := (le_div_iff₀ hσ).2 (by linarith only [hx,hs])
  have hb : 0 < ε/a := div_pos hε ha
  have hTarget : target ≤ H := (le_div_iff₀ hb).2 (by
    dsimp only [target,σ]
    linarith only [hS])
  have hHor : H ≤ target+Θ⁻¹^60 := (div_le_iff₀ hb).2 (by
    dsimp only [target,σ]
    linarith only [hShort])
  have hΘ₂ : 2 ≤ Θ := by
    dsimp only [target,σ] at ht
    linarith only [hΘ,ht,inv_nonneg.2 hσ.le]
  have hInv : Θ⁻¹ ≤ 1 := by
    simpa only [inv_one] using (inv_le_inv₀ (by linarith : (0:ℝ) < Θ)
      (by norm_num : (0:ℝ) < 1)).2 (by linarith : 1 ≤ Θ)
  have hWidth : Θ⁻¹^60 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.2 (by linarith)) hInv
  have hAlt : H ≤ Θ := by
    change 2+σ⁻¹+target ≤ Θ at hΘ
    linarith only [hHor,hWidth,hΘ,inv_nonneg.2 hσ.le]
  have hEnd : t₀+(ε/a)*H = S := by
    dsimp only [H]
    rw [mul_comm (ε/a),div_mul_cancel₀ _ hb.ne']
    ring
  refine ⟨hσ,hs,inv_pos.2 hx₀,hxi,ht,hTarget,hAlt,by linarith only [hHor,hWidth],?_⟩
  intro τ hτ
  exact ⟨le_add_of_nonneg_right (mul_nonneg hb.le hτ.1),
    hEnd ▸ add_le_add le_rfl (mul_le_mul_of_nonneg_left hτ.2 hb.le)⟩

set_option maxHeartbeats 5000000 in
theorem geometry_compression_guard {a ε G d H target C : ℝ} (ha : 1/2 ≤ a)
    (hε : 0 < ε) (hG : 1 ≤ G) (hd : 0 ≤ d) (hH : 1 ≤ H)
    (htarget : target ≤ H) (hC : 256 ≤ C)
    (hSmall : C*(ε*H*G^2+d)*H^40 ≤ 1) :
    60*(G+d)*target*ε < a := by
  let E := ε*H*G^2+d
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hE : 0 ≤ E := add_nonneg (mul_nonneg (mul_nonneg hε.le hH₀) (sq_nonneg _)) hd
  change C*E*H^40 ≤ 1 at hSmall
  have hCost : 256*E ≤ 1 := calc
    _ ≤ C*E := mul_le_mul_of_nonneg_right hC hE
    _ ≤ C*E*H^40 := le_mul_of_one_le_right (mul_nonneg (by linarith only [hC]) hE) (one_le_pow₀ hH)
    _ ≤ _ := hSmall
  have hG2 : G ≤ G^2 := by nlinarith only [hG,sq_nonneg (G-1)]
  have hEH : ε*H ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hG.trans hG2) (mul_nonneg hε.le hH₀)
    dsimp only [E] at hCost
    nlinarith only [hCost,h,hd]
  have hBudget : ε*H*(G+d) ≤ E := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hG2 (mul_nonneg hε.le hH₀))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hEH hd)
  calc
    _ ≤ 60*(G+d)*H*ε := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htarget (by positivity : 0 ≤ 60*(G+d))) hε.le
    _ = 60*(ε*H*(G+d)) := by ring
    _ ≤ 60*E := mul_le_mul_of_nonneg_left hBudget (by norm_num)
    _ < 1/2 := by linarith only [hCost]
    _ ≤ a := ha

theorem exp_ray_suppression {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x)
    (h : σ^2*x^2 ≤ 2) :
    Real.exp (-(1/(4*σ))) ≤ Real.exp (-(x/8)) := by
  apply Real.exp_le_exp.mpr
  have hs : σ*x ≤ 2 := by
    apply (sq_le_sq₀ (mul_nonneg hσ.le hx.le) (by norm_num : (0:ℝ) ≤ 2)).mp
    rw [mul_pow]
    linarith only [h]
  have hD : x/8 ≤ 1/(4*σ) := (le_div_iff₀ (by positivity : 0 < 4*σ)).mpr
    (by nlinarith only [hs])
  linarith only [hD]

end ChaplyginBlowup.Ray
