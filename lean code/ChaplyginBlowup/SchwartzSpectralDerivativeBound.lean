import ChaplyginBlowup.SobolevTrajectory
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Plancherel's estimate for each actual directional derivative on a
bounded Fourier support. -/

noncomputable section

open MeasureTheory InnerProductSpace LineDeriv
open scoped FourierTransform SchwartzMap LineDeriv RealInnerProductSpace

namespace ChaplyginBlowup.Sobolev

private theorem norm_fourier_lineDeriv_le (f : 𝓢(Space,ℂ)) (e ξ : Space) (he : ‖e‖ ≤ 1) :
    ‖(𝓕 (∂_{e} f)) ξ‖ ≤ (2*Real.pi*‖ξ‖)*‖(𝓕 f) ξ‖ := by
  have hTemperate : (inner ℝ · e).HasTemperateGrowth := ((innerSL ℝ).flip e).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq,SchwartzMap.smul_apply,SchwartzMap.smulLeftCLM_apply_apply hTemperate]
  change ‖(2*↑Real.pi*Complex.I : ℂ)*(⟪ξ,e⟫_ℝ • (𝓕 f) ξ)‖ ≤ _
  have scale : ‖(2*↑Real.pi*Complex.I : ℂ)‖ = 2*Real.pi := by
    rw [norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [norm_mul,scale,norm_smul,Real.norm_eq_abs]
  have hi : |⟪ξ,e⟫_ℝ| ≤ ‖ξ‖ := (abs_real_inner_le_norm ξ e).trans
    (mul_le_of_le_one_right (norm_nonneg ξ) he)
  have hScale : 0 ≤ (2:ℝ)*Real.pi := mul_nonneg zero_le_two Real.pi_pos.le
  calc
    _ ≤ (2*Real.pi)*(‖ξ‖*‖(𝓕 f) ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) hScale
    _ = _ := (mul_assoc _ _ _).symm

private theorem norm_fourier_iteratedLineDeriv_le {n : ℕ} (f : 𝓢(Space,ℂ))
    (d : Fin n → Space) (hd : ∀ k, ‖d k‖ ≤ 1) (ξ : Space) :
    ‖(𝓕 (∂^{d} f)) ξ‖ ≤ (2*Real.pi*‖ξ‖)^n*‖(𝓕 f) ξ‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let scale := 2*Real.pi*‖ξ‖
    rw [iteratedLineDerivOp_succ_left]
    calc
      _ ≤ scale*‖(𝓕 (∂^{Fin.tail d} f)) ξ‖ := norm_fourier_lineDeriv_le _ _ _ (hd 0)
      _ ≤ scale*(scale^n*‖(𝓕 f) ξ‖) := mul_le_mul_of_nonneg_left
        (ih (Fin.tail d) (fun k => hd k.succ)) (by positivity [norm_nonneg ξ])
      _ = _ := by rw [← mul_assoc,mul_comm scale,← pow_succ]

theorem norm_iteratedLineDeriv_toLp_le_of_fourier_support {n : ℕ} {R : ℝ} (_hR : 0 ≤ R)
    (f : 𝓢(Space,ℂ)) (d : Fin n → Space) (hd : ∀ k, ‖d k‖ ≤ 1)
    (support : ∀ ξ : Space, R < ‖ξ‖ → (𝓕 f) ξ = 0) :
    ‖(∂^{d} f).toLp 2‖ ≤ (2*Real.pi*R)^n*‖f.toLp 2‖ := by
  have normFourier (g : 𝓢(Space,ℂ)) :
      ‖g.toLp 2 (volume : Measure Space)‖ = ‖(𝓕 g).toLp 2 volume‖ := by
    have h := (Lp.norm_fourier_eq (g.toLp 2 (volume : Measure Space))).symm
    rw [SchwartzMap.toLp_fourier_eq] at h
    exact h
  rw [normFourier (∂^{d} f),normFourier f]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(𝓕 (∂^{d} f)).coeFn_toLp 2 volume,(𝓕 f).coeFn_toLp 2 volume] with ξ hDer hf
  rw [hDer,hf]
  rcases le_or_gt ‖ξ‖ R with hInside | hOutside
  · exact (norm_fourier_iteratedLineDeriv_le f d hd ξ).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity [Real.pi_pos])
        (mul_le_mul_of_nonneg_left hInside (mul_nonneg (by norm_num) Real.pi_pos.le)) _)
      (norm_nonneg _))
  · have h := norm_fourier_iteratedLineDeriv_le f d hd ξ
    rw [support ξ hOutside,norm_zero,mul_zero] at h ⊢
    exact h

end ChaplyginBlowup.Sobolev
