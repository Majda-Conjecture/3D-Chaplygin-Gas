import ChaplyginBlowup.HarmonicScaling
import ChaplyginBlowup.ShellAdjoint

/-! Spatial annular estimates for the Helmholtz projection, covering both adjacent and nonadjacent annuli. -/
noncomputable section
open Set MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Dyadic
open LocalHarmonic Helmholtz

private theorem norm_sq_restrict (j : ℤ) (G : Fields volume) :
    ‖restrictInput j G‖^2 = ∫ x in shell j, ‖G x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator (shell_measurable j)]
  apply integral_congr_ae
  filter_upwards [restrictInput_ae j G] with x hx
  rw [real_inner_self_eq_norm_sq, hx]
  by_cases hm : x ∈ shell j <;> simp [Set.indicator,hm]

private theorem shell_real_volume (j : ℤ) :
    volume.real (shell j) ≤ (32 * Real.pi / 3) * (radius j)^3 := by
  have h := ENNReal.toReal_mono (show ENNReal.ofReal (2*radius j)^3 *
    ENNReal.ofReal (Real.pi * 4 / 3) ≠ ⊤ by finiteness) (shell_volume j)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity [radius_pos j]),
    ENNReal.toReal_ofReal (by positivity)] at h
  exact h.trans_eq (by ring)

def decayConstant := max (32768:ℝ) (Real.sqrt (32*Real.pi/3) * interiorConstant)

theorem decayConstant_nonneg : 0 ≤ decayConstant :=
  (show (0:ℝ) ≤ 32768 by norm_num).trans (le_max_left _ _)

private theorem block_inside (i j : ℤ) (hsmall : 2*radius j ≤ radius i/16) (F : Fields volume) :
    ‖shellBlock i j F‖ ≤ decayConstant * (Real.sqrt (radius j / radius i))^3 *
      ‖restrictInput i F‖ := by
  let G := projection volume (restrictInput i F)
  let c := interiorConstant^2 / (radius i)^3
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (pow_nonneg (radius_pos i).le _)
  have hmeas : volume (shell j) ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (shell_volume j)
  have hpoint := projection_inner_pointwise i F
  have ha : ∀ᵐ x ∂volume.restrict (shell j), ‖G x‖^2 ≤ c * ‖G‖^2 := by
    rw [ae_restrict_iff' (shell_measurable j)]
    filter_upwards [hpoint] with x hx hmem
    have hb : ‖x‖ ≤ radius i / 16 := (le_of_lt hmem.2).trans (by rwa [radius_succ])
    have hp := hx (show x ∈ closedBall (0 : Space) (radius i/16) by simpa using hb)
    change ‖G x‖^2 ≤ c * lpNorm (G : Space → Space) 2 volume ^ 2 at hp
    rwa [← toReal_eLpNorm (Lp.memLp G).aestronglyMeasurable, ← Lp.norm_def] at hp
  have he : ‖shellBlock i j F‖^2 ≤ (32*Real.pi/3)*(radius j)^3 * (c * ‖G‖^2) := by
    change ‖restrictInput j G‖^2 ≤ _
    rw [norm_sq_restrict]
    calc
      _ ≤ ∫ _ in shell j, c * ‖G‖^2 := integral_mono_ae
        (((memLp_two_iff_integrable_sq_norm (Lp.memLp G).1).mp (Lp.memLp G)).integrableOn)
        (integrableOn_const hmeas) ha
      _ = volume.real (shell j) * (c * ‖G‖^2) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (shell_real_volume j) (mul_nonneg hc (sq_nonneg _))
  have hp : 0 ≤ interiorConstant := lpNorm_nonneg
  have ha' : 0 ≤ radius j / radius i := div_nonneg (radius_pos j).le (radius_pos i).le
  have hs : ((Real.sqrt (radius j / radius i))^3)^2 = (radius j / radius i)^3 := by
    rw [show ∀ a:ℝ, (a^3)^2 = (a^2)^3 by intro a; ring, Real.sq_sqrt ha']
  have hcst : 0 ≤ (32*Real.pi/3 : ℝ) := by positivity
  have he' : ‖shellBlock i j F‖ ≤
      (Real.sqrt (32*Real.pi/3) * interiorConstant) * (Real.sqrt (radius j/radius i))^3 * ‖G‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply he.trans_eq
    simp only [mul_pow, Real.sq_sqrt hcst, hs, c, div_pow]
    ring
  exact he'.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    (projection_bound _) (norm_nonneg _) (by positivity [decayConstant_nonneg]))

private theorem block_smaller_radius (i j : ℤ) (hji : radius j ≤ radius i) (F : Fields volume) :
    ‖shellBlock i j F‖ ≤ decayConstant * (Real.sqrt (sizeRatio i j))^3 * ‖restrictInput i F‖ := by
  rw [sizeRatio, min_eq_right hji, max_eq_left hji]
  by_cases hs : 2 * radius j ≤ radius i/16
  · exact block_inside i j hs F
  have hr : (1/32 : ℝ) ≤ radius j / radius i :=
    (le_div_iff₀ (radius_pos i)).mpr (by linarith [lt_of_not_ge hs])
  have hroot : (1/32 : ℝ) ≤ Real.sqrt (radius j / radius i) :=
    (Real.le_sqrt (by norm_num) (hr.trans' (by norm_num))).mpr (by linarith)
  have hcoef : (1:ℝ) ≤ decayConstant * (Real.sqrt (radius j / radius i))^3 := by
    calc
      _ = (32768:ℝ) * (1/32:ℝ)^3 := by norm_num
      _ ≤ _ := mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by norm_num) hroot 3)
        (by norm_num) decayConstant_nonneg
  exact ((restrict_norm_le j _).trans (projection_bound _)).trans
    (le_mul_of_one_le_left (norm_nonneg _) hcoef)

/-- All radii, arbitrary L² vector input, and one absolute constant independent of both shells. -/
theorem projection_decay (i j : ℤ) (F : Fields volume) :
    eLpNorm (projection volume (restrictInput i F)) 2 (volume.restrict (shell j)) ≤
      ENNReal.ofReal (decayConstant * (Real.sqrt (sizeRatio i j))^3) *
        eLpNorm F 2 (volume.restrict (shell i)) := by
  have hc : 0 ≤ decayConstant * (Real.sqrt (sizeRatio i j))^3 :=
    mul_nonneg decayConstant_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
  have hblock : ‖shellBlock i j F‖ ≤
      decayConstant * (Real.sqrt (sizeRatio i j))^3 * ‖restrictInput i F‖ := by
    rcases le_total (radius j) (radius i) with hji | hij
    · exact block_smaller_radius i j hji F
    · apply shellBlock_reverse_bound i j hc
      intro G
      simpa only [sizeRatio, min_comm (radius j), max_comm (radius j)] using
        block_smaller_radius j i hij G
  have he := ENNReal.ofReal_le_ofReal hblock
  simpa only [ENNReal.ofReal_mul hc, shellBlock, ofReal_norm, restrictInput_enorm] using he

end ChaplyginBlowup.Dyadic
