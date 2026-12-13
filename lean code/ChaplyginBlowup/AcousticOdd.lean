import ChaplyginBlowup.Equation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! The radius is constant along the semicircle, so the same bound B(‖x‖) holds at every point of the arc. -/
noncomputable section
open Set Module
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

private theorem orthogonal_same_radius {x : Space} (hx : x ≠ 0) :
    ∃ y : Space, ⟪x,y⟫ = 0 ∧ ‖y‖ = ‖x‖ := by
  let : Fact (finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hx
  let w : Space := (b (0:Fin 2)).val
  have hperp : ⟪x,w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b (0:Fin 2)).property
  have hw : ‖w‖ = 1 := b.orthonormal.1 (0:Fin 2)
  refine ⟨‖x‖ • w,by rw [real_inner_smul_right,hperp,mul_zero],?_⟩
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),hw,mul_one]

private theorem unit_combination {x y : Space} (ho : ⟪x,y⟫ = 0) (hn : ‖y‖ = ‖x‖)
    (a b : ℝ) (hab : a^2 + b^2 = 1) : ‖a • x + b • y‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = (a^2+b^2)*‖x‖^2 := by
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,norm_smul,norm_smul,hn]
      simp only [Real.norm_eq_abs,mul_pow,sq_abs]; ring
    _ = _ := by rw [hab,one_mul]

/-- For an odd velocity, a gradient bound on the sphere alone controls the velocity
there. Neither an integral from the origin nor a bound on smaller radii is used. -/
theorem odd_semicircle_bound {v : Space → Space} {B : ℝ → ℝ} (hodd : ∀ x, v (-x) = -v x)
    (hv : Differentiable ℝ v) (hb : ∀ z, ‖fderiv ℝ v z‖ ≤ B ‖z‖) (x : Space) :
    ‖v x‖ ≤ (Real.pi/2)*‖x‖*B ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    have h := hodd 0
    simp only [neg_zero] at h
    have h₂ : (2:ℝ) • v 0 = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
    have hz : v 0 = 0 := (smul_eq_zero.mp h₂).resolve_left (by norm_num)
    simp [hz]
  obtain ⟨y,ho,hn⟩ := orthogonal_same_radius hx
  let z (s : ℝ) := Real.cos s • x + Real.sin s • y
  let d (s : ℝ) := (-Real.sin s) • x + Real.cos s • y
  have hz (s : ℝ) : ‖z s‖ = ‖x‖ := unit_combination ho hn _ _ (by linarith only [Real.sin_sq_add_cos_sq s])
  have hd (s : ℝ) : ‖d s‖ = ‖x‖ := unit_combination ho hn _ _ (by simpa only [neg_sq] using Real.sin_sq_add_cos_sq s)
  have hder (s : ℝ) : HasDerivAt z (d s) s := ((Real.hasDerivAt_cos s).smul_const x).add
    ((Real.hasDerivAt_sin s).smul_const y)
  have he : ∀ s ∈ Icc (0:ℝ) Real.pi, HasDerivWithinAt (fun t => v (z t))
      (fderiv ℝ v (z s) (d s)) (Icc 0 Real.pi) s :=
    fun s _ => ((hv (z s)).hasFDerivAt.comp_hasDerivAt s (hder s)).hasDerivWithinAt
  have hbnd : ∀ s ∈ Ico (0:ℝ) Real.pi, ‖fderiv ℝ v (z s) (d s)‖ ≤ B ‖x‖ * ‖x‖ := by
    intro s _
    exact ((fderiv ℝ v (z s)).le_opNorm _).trans (by rw [hd,← hz s]; exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' he hbnd Real.pi (right_mem_Icc.mpr Real.pi_pos.le)
  have hneg : -v x - v x = -((2:ℝ) • v x) := by rw [two_smul]; abel
  simp only [z,Real.cos_pi,Real.sin_pi,neg_one_smul,zero_smul,add_zero,Real.cos_zero,Real.sin_zero,one_smul,
    hodd,hneg,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),sub_zero] at h
  linarith only [h]

end ChaplyginBlowup.Acoustic
