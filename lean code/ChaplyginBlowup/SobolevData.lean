import ChaplyginBlowup.Statement
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Every smooth compactly supported function belongs to Hˢ for every finite s.
Rescale the frequency to account for the factor 2π in Mathlib's Fourier phase. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace FourierTransform SchwartzMap ENNReal ContDiff

namespace ChaplyginBlowup

/-- Mathlib's Fourier transform at ξ equals the transform with no 2π in the phase evaluated at 2πξ. -/
theorem fourier_rescaled (f : Space → ℝ) (ξ : Space) :
    𝓕 (fun x => (f x : ℂ)) ξ = fourier f ((2 * Real.pi) • ξ) := by
  rw [Real.fourier_eq', fourier]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem fourier_schwartz {f : Space → ℝ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ g : 𝓢(Space, ℂ), ∀ ξ, g ξ = fourier f ξ := by
  let F := (hc.toSchwartzMap hs).postcompCLM Complex.ofRealCLM
  have hπ : 2 * Real.pi ≠ 0 := (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos).ne'
  let e : Space ≃L[ℝ] Space := ContinuousLinearEquiv.smulLeft (Units.mk0 (2*Real.pi)⁻¹ (inv_ne_zero hπ))
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕 F), ?_⟩
  intro ξ
  change 𝓕 (fun x => (f x : ℂ)) ((2*Real.pi)⁻¹ • ξ) = _
  rw [fourier_rescaled, smul_smul, mul_inv_cancel₀ hπ, one_smul]

theorem hsSq_lt_top {f : Space → ℝ} (s : ℝ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    hsSq s f < (⊤ : ℝ≥0∞) := by
  obtain ⟨g,hg⟩ := fourier_schwartz hs hc
  let w := fun ξ : Space => (1 + ‖ξ‖^2)^(s/2)
  have hw : w.HasTemperateGrowth := Function.hasTemperateGrowth_one_add_norm_sq_rpow Space _
  let G := SchwartzMap.smulLeftCLM ℂ w g
  have he (ξ : Space) : ‖G ξ‖^2 = (1+‖ξ‖^2)^s * ‖fourier f ξ‖^2 := by
    rw [show G ξ = w ξ • g ξ from SchwartzMap.smulLeftCLM_apply_apply hw g ξ,
      norm_smul, hg ξ, mul_pow, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 2
    norm_num
  have hI := (G.memLp (2 : ℕ) volume).integrable_norm_pow (p := 2) (by decide)
  have hf : Integrable (fun ξ : Space => (1+‖ξ‖^2)^s * ‖fourier f ξ‖^2) :=
    hI.congr (Filter.Eventually.of_forall he)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.lintegral_lt_top

/-- For smooth compactly supported functions, the Hˢ regularity condition and the initial data norm use the same Fourier normalization. -/
theorem Sobolev.exists_weighted_transform_of_compact {f : Space → ℝ} (s : ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ u g : Sobolev.SpatialL2, (⇑u) =ᵐ[volume] (fun x => (f x : ℂ)) ∧
      Sobolev.IsWeightedTransform s u g ∧ ‖g‖ ^ 2 = (hsSq s f).toReal := by
  let F := (hc.toSchwartzMap hf).postcompCLM Complex.ofRealCLM
  let G := SchwartzMap.smulLeftCLM ℂ (Sobolev.weight s) (𝓕 F)
  let scale := 2 * Real.pi
  have hscale : 0 < scale := mul_pos (by norm_num) Real.pi_pos
  let D : Space →L[ℝ] Space := scale • ContinuousLinearMap.id ℝ Space
  have hw : (Sobolev.weight s).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (s / 2)).comp D.hasTemperateGrowth
  refine ⟨F.toLp 2 volume, G.toLp 2 volume, F.coeFn_toLp 2 volume, ?_, ?_⟩
  · unfold Sobolev.IsWeightedTransform
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [G.coeFn_toLp 2 volume, (𝓕 F).coeFn_toLp 2 volume] with ξ hg hF
    rw [hg, hF]
    exact SchwartzMap.smulLeftCLM_apply_apply hw _ _
  · let P := fun ξ : Space => (1 + ‖ξ‖ ^ 2) ^ s * ‖fourier f ξ‖ ^ 2
    have hP (ξ : Space) : 0 ≤ P ξ := by dsimp [P]; positivity
    have he (ξ : Space) : ‖G ξ‖ ^ 2 = P (scale • ξ) := by
      rw [show G ξ = Sobolev.weight s ξ • (𝓕 F) ξ from
        SchwartzMap.smulLeftCLM_apply_apply hw _ _]
      change ‖Sobolev.weight s ξ • 𝓕 (fun x => (f x : ℂ)) ξ‖ ^ 2 = _
      rw [fourier_rescaled, norm_smul, mul_pow, Real.norm_of_nonneg (by
        unfold Sobolev.weight
        positivity)]
      unfold Sobolev.weight P
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num [scale]
    have hnorm : ‖G.toLp 2 volume‖ ^ (2 : ℕ) = ∫ ξ, ‖G ξ‖ ^ (2 : ℕ) := by
      rw [SchwartzMap.norm_toLp' (p := 2) (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      let a : ℝ := ∫ ξ, ‖G ξ‖ ^ (2 : ℕ)
      have ha : 0 ≤ a := integral_nonneg (fun _ => sq_nonneg _)
      change (a ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) = a
      rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt ha]
    obtain ⟨g, hg⟩ := fourier_schwartz hf hc
    have hPc : Continuous P := by
      simp only [P, ← hg]
      have hb (ξ : Space) : (1 + ‖ξ‖ ^ (2 : ℕ) : ℝ) ≠ 0 := by positivity
      exact ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun ξ => Or.inl (hb ξ))).mul (g.continuous.norm.pow 2)
    calc
      ‖G.toLp 2 volume‖ ^ 2 = ∫ ξ, P (scale • ξ) :=
        hnorm.trans (integral_congr_ae (Filter.Eventually.of_forall he))
      _ = (hsSq s f).toReal := by
        rw [Measure.integral_comp_smul_of_nonneg volume P scale (hR := hscale.le),
          finrank_euclideanSpace_fin, smul_eq_mul, hsSq, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hscale.le _))]
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hP)
          hPc.aestronglyMeasurable]

theorem dataSize_lt_top (s : ℝ) {d : Data}
    (hv : ContDiff ℝ ∞ d.v) (hc : HasCompactSupport d.v)
    (hρ : ContDiff ℝ ∞ (fun x => d.ρ x - 1)) (hcρ : HasCompactSupport (fun x => d.ρ x - 1)) :
    dataSize s d < (⊤ : ℝ≥0∞) := by
  have hsum : (∑ i : Fin 3, hsSq s (fun x => d.v x i)) < ⊤ := by
    apply ENNReal.sum_lt_top.mpr
    intro i _
    exact hsSq_lt_top s ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hv)
      (hc.comp_left (g := fun z : Space => z i) rfl)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num) hsum.ne,
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hsSq_lt_top s hρ hcρ).ne⟩

theorem fourier_const_mul (a : ℝ) (f : Space → ℝ) (ξ : Space) :
    fourier (fun x => a * f x) ξ = (a:ℂ) * fourier f ξ := by
  simp only [fourier, Complex.ofReal_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem hsSq_const_mul (a s : ℝ) (f : Space → ℝ) :
    hsSq s (fun x => a * f x) = ENNReal.ofReal (a^2) * hsSq s f := by
  have he (ξ : Space) : ENNReal.ofReal ((1+‖ξ‖^2)^s * ‖fourier (fun x => a*f x) ξ‖^2) =
      ENNReal.ofReal (a^2) * ENNReal.ofReal ((1+‖ξ‖^2)^s * ‖fourier f ξ‖^2) := by
    rw [fourier_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  simp only [hsSq, he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]

end ChaplyginBlowup
