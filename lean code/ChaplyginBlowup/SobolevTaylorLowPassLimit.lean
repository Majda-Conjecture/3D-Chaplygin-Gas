import ChaplyginBlowup.SobolevTaylorLowPass
import ChaplyginBlowup.SobolevTrajectory
import ChaplyginBlowup.HilbertL2Dominated
import Mathlib.Analysis.SpecificLimits.Basic

/-! The actual low-pass converges to the original field in spatial L². -/

noncomputable section

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap Topology

namespace ChaplyginBlowup.Sobolev

theorem tendsto_taylorLowPass_toLp (f : 𝓢(Space,ℂ)) :
    Tendsto (fun j : ℕ => (taylorLowPass j f).toLp 2 volume) atTop (𝓝 (f.toLp 2 volume)) := by
  let H : 𝓢(Space,ℂ) := 𝓕 f
  let W (j : ℕ) : SpatialL2 := (taylorLowPass j f).toLp 2 volume-f.toLp 2 volume
  let U (j : ℕ) : SpatialL2 := 𝓕 (W j)
  let b (j : ℕ) (ξ : Space) := taylorCutoff (((2:ℝ)^j)⁻¹ • ξ)-1
  have read (j : ℕ) : (U j : Space → ℂ) =ᵐ[volume] fun ξ => b j ξ*H ξ := by
    have e : U j = (𝓕 (taylorLowPass j f)).toLp 2 volume-H.toLp 2 volume := by
      change Lp.fourierTransformₗᵢ Space ℂ ((taylorLowPass j f).toLp 2 volume-f.toLp 2 volume) = _
      rw [map_sub]
      change 𝓕 ((taylorLowPass j f).toLp 2 volume)-𝓕 (f.toLp 2 volume) = _
      rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
    rw [e]
    filter_upwards [Lp.coeFn_sub ((𝓕 (taylorLowPass j f)).toLp 2 volume) (H.toLp 2 volume),
      (𝓕 (taylorLowPass j f)).coeFn_toLp 2 volume,H.coeFn_toLp 2 volume] with ξ hSub hPass hH
    rw [hSub,Pi.sub_apply,hPass,hH,fourier_taylorLowPass]
    change taylorCutoff (((2:ℝ)^j)⁻¹ • ξ)*H ξ-H ξ =
      (taylorCutoff (((2:ℝ)^j)⁻¹ • ξ)-1)*H ξ
    rw [sub_mul,one_mul]
  have hInt : Integrable (fun ξ : Space => ‖H ξ‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (H.memLp 2 volume).1).mp (H.memLp 2 volume)
  have major (j : ℕ) : ∀ᵐ ξ : Space, ‖U j ξ‖^2 ≤ ‖H ξ‖^2 := by
    have hAtZero : taylorCutoff 0 = 1 := taylorCutoff_one (by simp)
    filter_upwards [read j] with ξ hξ
    have h : ‖b j ξ‖ ≤ 1 := by
      dsimp only [b]
      rw [← hAtZero]
      exact norm_taylorCutoff_sub_le_one _ _
    rw [hξ,norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) h) 2
  have growing : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have vanish (ξ : Space) : ∀ᶠ j : ℕ in atTop, b j ξ = 0 := by
    filter_upwards [growing.eventually (eventually_ge_atTop ‖ξ‖)] with j hj
    have hj₀ : 0 < (2:ℝ)^j := by positivity
    have h : ‖((2:ℝ)^j)⁻¹ • ξ‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hj₀.le),← div_eq_inv_mul]
      exact (div_le_one hj₀).mpr hj
    dsimp only [b]
    rw [taylorCutoff_one h,sub_self]
  have all : ∀ᵐ ξ : Space, ∀ j, U j ξ = b j ξ*H ξ := ae_all_iff.mpr read
  have lim : ∀ᵐ ξ : Space, Tendsto (fun j => U j ξ) atTop (𝓝 (0:ℂ)) := by
    filter_upwards [all] with ξ hξ
    refine tendsto_const_nhds.congr' ((vanish ξ).mono fun j hj => ?_)
    change 0 = U j ξ
    rw [hξ j,hj,zero_mul]
  have h := tendsto_hilbertL2_zero_of_dominated U (fun ξ => ‖H ξ‖^2) hInt major lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hN : Tendsto (fun j => ‖U j‖) atTop (𝓝 (0:ℝ)) := by simpa only [norm_zero] using h.norm
  exact hN.congr (fun j => Lp.norm_fourier_eq (W j))

end ChaplyginBlowup.Sobolev
