import ChaplyginBlowup.CoupledForceContraction
import ChaplyginBlowup.RadialCouplingBudget

/-! Combine the actual force, velocity and acoustic norm bounds at the
scales used for the ordinary-source inverse. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Dyadic TimeSobolev

theorem coupled_radial_contraction {T C κ : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hκ : 0 < κ)
    {a : ℝ} (ha : 0 ≤ a) (hTa : a ≤ C*T)
    {B : ℝ → ℝ} (hB : AEStronglyMeasurable B (volume.restrict (Ioi 0)))
    {E : Type*} [NormedAddCommGroup E] {ρ : SpaceTime → ℝ}
    (G H P Q : MassSlabL2 T ρ) (u v : E)
    (hu : ‖u‖ ≤ (a/κ)*‖G-H‖) (hv : ‖v‖ ≤ a*‖u‖)
    {A M X : ℝ≥0∞} :
    let μ := volume.restrict (Ioi (0:ℝ))
    let n := eLpNorm B 1 μ + (ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 μ
    let J₀ := ENNReal.ofReal (C/κ)
    let J₁ := ENNReal.ofReal C
    n ≤ 1 →
    X ≤ A*(eLpNorm B 2 μ*‖u‖ₑ+eLpNorm (fun r => B r^2) 2 μ*‖v‖ₑ) →
    ‖P-Q‖ₑ ≤ M*eLpNorm B 2 μ*X →
    ‖P-Q‖ₑ ≤ M*A*J₀*(1+J₁)*n^2*‖G-H‖ₑ := by
  intro μ n J₀ J₁ hn hX hOut
  let r := (ENNReal.ofReal T)^(1/2:ℝ)
  have hr : r^2 = ENNReal.ofReal T := by
    dsimp only [r]
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  have hs : r^3 = (ENNReal.ofReal T)^(3/2:ℝ) := by
    dsimp only [r]
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  have ⟨_,hb,hd⟩ := radial_coupling_budget (T := T) hB
  have hu' : ‖u‖ₑ ≤ J₀*r^2*‖G-H‖ₑ := by
    have he : a/κ ≤ (C/κ)*T := by
      apply (div_le_iff₀ hκ).2
      calc
        a ≤ C*T := hTa
        _ = (C/κ)*T*κ := by field_simp
    have hg := mul_le_mul_of_nonneg_right he (norm_nonneg (G-H))
    rw [hr]
    simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ C/κ),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (C/κ)*T),ofReal_norm,J₀]
      using ENNReal.ofReal_le_ofReal (hu.trans hg)
  have hv' : ‖v‖ₑ ≤ J₁*r^2*‖u‖ₑ := by
    have hg := mul_le_mul_of_nonneg_right hTa (norm_nonneg u)
    rw [hr]
    simpa only [ENNReal.ofReal_mul hC,ENNReal.ofReal_mul (mul_nonneg hC hT.le),
      ofReal_norm,J₁] using ENNReal.ofReal_le_ofReal (hv.trans hg)
  exact coupled_force_difference_bound hn (show r*eLpNorm B 2 μ ≤ n from hb)
    (by rw [hs]; exact hd) hu' hv' hX hOut

theorem coupled_force_small_threshold {K : ℝ≥0∞} (hK : K ≠ ⊤) :
    ∃ n₀ : ℝ, 0 < n₀ ∧ ENNReal.ofReal n₀ ≤ 1 ∧
      ∀ n : ℝ≥0∞, n ≤ ENNReal.ofReal n₀ → K*n^2 ≤ (2:ℝ≥0∞)⁻¹ := by
  let D := K.toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  let n₀ := (2*(D+1))⁻¹
  have h₀ : 0 < n₀ := by positivity
  have h₁ : n₀ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by linarith)
  have hN : ENNReal.ofReal n₀ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h₁
  refine ⟨n₀,h₀,hN,fun n hn => ?_⟩
  have hKn : D*n₀^2 ≤ (2:ℝ)⁻¹ := calc
    _ ≤ D*n₀ := mul_le_mul_of_nonneg_left
      (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right h₁ h₀.le) hD
    _ ≤ (D+1)*n₀ := mul_le_mul_of_nonneg_right (by linarith) h₀.le
    _ = _ := by
      dsimp only [n₀]
      field_simp
  have hEn : K*(ENNReal.ofReal n₀)^2 ≤ (2:ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_pow h₀.le,← ENNReal.ofReal_toReal hK,
      ← ENNReal.ofReal_mul hD]
    have hHalf : ENNReal.ofReal ((2:ℝ)⁻¹) = (2:ℝ≥0∞)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_le_ofReal hKn).trans_eq hHalf
  exact (mul_le_mul_right (pow_le_pow_left' hn 2) K).trans hEn

theorem coupled_to_norm_contraction {T : ℝ} {ρ : SpaceTime → ℝ}
    {K n : ℝ≥0∞} (hSmall : K*n^2 ≤ (2:ℝ≥0∞)⁻¹)
    (F G H P Q : MassSlabL2 T ρ)
    (hBound : ‖P-Q‖ₑ ≤ K*n^2*‖G-H‖ₑ) :
    ‖(F+P)-(F+Q)‖ ≤ (1/2:ℝ)*‖G-H‖ := by
  have he : (F+P)-(F+Q) = P-Q := by abel
  rw [he]
  have hb := hBound.trans (mul_le_mul_left hSmall ‖G-H‖ₑ)
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ ⊤) enorm_ne_top) hb
  simpa only [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,one_div] using h

end ChaplyginBlowup.Acoustic
