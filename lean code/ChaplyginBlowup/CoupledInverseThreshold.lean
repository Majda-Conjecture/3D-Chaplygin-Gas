import ChaplyginBlowup.CoupledRadialContraction
import ChaplyginBlowup.AcousticDensityEnvelope

/-! A single radial smallness threshold supplies the acoustic absorption
and the contraction of the same force. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz

theorem jacobi_time_constant_le {T R C : ℝ} (hT : 0 ≤ T) (hC : 0 < C)
    (hR : R ≤ 2*Real.log (Real.pi*C)) :
    0 ≤ (T/Real.pi)*Real.exp (R/2) ∧ (T/Real.pi)*Real.exp (R/2) ≤ C*T := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hExp : Real.exp (R/2) ≤ Real.pi*C := by
    rw [← Real.exp_log (mul_pos hπ hC)]
    exact Real.exp_le_exp.mpr (by linarith only [hR])
  refine ⟨by positivity, ?_⟩
  calc
    (T/Real.pi)*Real.exp (R/2) ≤ (T/Real.pi)*(Real.pi*C) :=
      mul_le_mul_of_nonneg_left hExp (div_nonneg hT hπ.le)
    _ = C*T := by field_simp [hπ.ne'] <;> ring

theorem radial_inverse_budget_smul (T s : ℝ) (B : ℝ → ℝ) :
    let μ := volume.restrict (Ioi (0:ℝ))
    eLpNorm (s • B) 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm (s • B) 4 μ =
      ‖s‖ₑ*(eLpNorm B 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 μ) := by
  intro μ
  simp only [eLpNorm_const_smul,mul_add] <;> ac_rfl

set_option maxHeartbeats 4700000 in
theorem exists_radial_inverse_threshold {δ C P : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hP : 0 ≤ P)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n r : ℝ≥0∞, r ≤ n → n ≤ ENNReal.ofReal ε →
      n ≤ 1 ∧ r ≤ ENNReal.ofReal δ ∧
      (ENNReal.ofReal C*(4+2*ENNReal.ofReal P))*r ≤ (2:ℝ≥0∞)⁻¹ ∧
      K*n^2 ≤ (2:ℝ≥0∞)⁻¹ := by
  obtain ⟨η,hη,hOne,hForce⟩ := coupled_force_small_threshold hK
  let A := C*(4+2*P)
  let d := (2*(A+1))⁻¹
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hAd : A*d ≤ (2:ℝ)⁻¹ := by
    dsimp only [d]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : 0 < 2*(A+1))).2
    have h : (2:ℝ)⁻¹*(2*(A+1)) = A+1 := by ring
    rw [h]
    exact le_add_of_nonneg_right zero_le_one
  have hCoeff : ENNReal.ofReal A = ENNReal.ofReal C*(4+2*ENNReal.ofReal P) := by
    dsimp only [A]
    rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 4)
      (mul_nonneg (by norm_num) hP),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hAbsorb : (ENNReal.ofReal C*(4+2*ENNReal.ofReal P))*ENNReal.ofReal d ≤ (2:ℝ≥0∞)⁻¹ := by
    have he : ENNReal.ofReal ((2:ℝ)⁻¹) = (2:ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
    rw [← hCoeff,← ENNReal.ofReal_mul hA,← he]
    exact ENNReal.ofReal_le_ofReal hAd
  let ε := min δ (min d η)
  have hε : 0 < ε := lt_min hδ (lt_min hd hη)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεd : ε ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hε,?_⟩
  intro n r hr hn
  have hN := hn.trans (ENNReal.ofReal_le_ofReal hεη)
  have hR := hr.trans hn
  refine ⟨hN.trans hOne,hR.trans (ENNReal.ofReal_le_ofReal hεδ),?_,hForce n hN⟩
  exact (mul_le_mul' le_rfl (hR.trans (ENNReal.ofReal_le_ofReal hεd))).trans hAbsorb

theorem exists_radial_inverse_threshold_with_density {δ C P c₀ : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hP : 0 ≤ P) (hc : 0 < c₀)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n r : ℝ≥0∞, r ≤ n → n ≤ ENNReal.ofReal ε →
      n ≤ 1 ∧ r ≤ ENNReal.ofReal δ ∧ r ≤ ENNReal.ofReal (c₀*annularDensityThreshold) ∧
      ENNReal.ofReal C*((4+2*ENNReal.ofReal P)*r) ≤ (2:ℝ≥0∞)⁻¹ ∧
      K*n^2 ≤ (2:ℝ≥0∞)⁻¹ := by
  let d := min δ (c₀*annularDensityThreshold)
  have hd : 0 < d := lt_min hδ (mul_pos hc annularDensityThreshold_pos)
  obtain ⟨ε,hε,hBounds⟩ := exists_radial_inverse_threshold hd hC hP hK
  refine ⟨ε,hε,?_⟩
  intro n r hr hn
  obtain ⟨hOne,hd',hAc,hF⟩ := hBounds n r hr hn
  exact ⟨hOne, hd'.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)),
    hd'.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)), by rwa [← mul_assoc], hF⟩

end ChaplyginBlowup.Acoustic
