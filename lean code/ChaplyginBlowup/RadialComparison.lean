import ChaplyginBlowup.RadialAnnulus
import ChaplyginBlowup.OrdinarySource
import ChaplyginBlowup.HarmonicScaling
import ChaplyginBlowup.FieldSourceNorm

/-! Extend the comparison on adjacent annuli from test functions to the quotient u/‖x‖ for a homogeneous Sobolev potential u. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace Pointwise
namespace ChaplyginBlowup.Hardy
open ChaplyginBlowup.Dyadic Helmholtz

private theorem lpNorm_restrict_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (j : ℤ) (f : Space → E) (hf : MemLp f 2 (volume.restrict (shell j))) :
    lpNorm f 2 (volume.restrict (shell j))^2 = ∫ x in shell j, ‖f x‖^2 := by
  have he : ‖hf.toLp f‖ = lpNorm f 2 (volume.restrict (shell j)) := by
    rw [Lp.norm_toLp,toReal_eLpNorm hf.1]
  rw [← he, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

private theorem test_radial_comparison (φ : ScalarTest) (j : ℤ) :
    let Q := fun x : Space => φ x / ‖x‖
    let N (i : ℤ) := eLpNorm Q 2 (volume.restrict (shell i))
    let G (i : ℤ) := eLpNorm (gradient φ) 2 (volume.restrict (shell i))
    N j ≤ (3/4 : ℝ≥0∞) * N (j+1) + (G j + G (j+1)) := by
  let Q := fun x : Space => φ x / ‖x‖
  let P := fun x : Space => φ ((2:ℝ) • x) / ‖x‖
  let μ (i : ℤ) := volume.restrict (shell i)
  have hG := gradient_memLp (μ := volume) φ.contDiff φ.hasCompactSupport
  have hQ : MemLp Q 2 volume := ⟨(φ.continuous.measurable.div continuous_norm.measurable).aestronglyMeasurable,
    (test_hardy φ).trans_lt (ENNReal.mul_lt_top (by norm_num) hG.2)⟩
  have hformula (x : Space) : P x = 2 * Q ((2:ℝ) • x) := by
    simp only [P,Q,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    by_cases hx : x = 0
    · simp [hx]
    · field_simp [norm_ne_zero_iff.mpr hx]
  have hP : MemLp P 2 volume :=
    (memLp_congr_ae (Eventually.of_forall hformula)).mpr
      ((LocalHarmonic.memLp_dilation Q hQ 2 (by norm_num)).const_mul (2:ℝ))
  let N (i : ℤ) := lpNorm Q 2 (μ i)
  let G (i : ℤ) := lpNorm (gradient φ) 2 (μ i)
  have hdiff : lpNorm (P-Q) 2 (μ j)^2 ≤ (G j)^2 + (G (j+1))^2 := by
    rw [lpNorm_restrict_square j _ ((hP.sub hQ).restrict (shell j)),
      show G j ^ 2 = _ from lpNorm_restrict_square j _ (hG.restrict (shell j)),
      show G (j+1) ^ 2 = _ from lpNorm_restrict_square (j+1) _ (hG.restrict (shell (j+1)))]
    simpa only [Pi.sub_apply,P,Q,← sub_div,Real.norm_eq_abs,sq_abs] using radial_step_energy φ j
  have hsc : lpNorm P 2 (μ j)^2 = (1/2:ℝ) * N (j+1)^2 := by
    rw [lpNorm_restrict_square j _ (hP.restrict (shell j)),
      show N (j+1)^2 = _ from lpNorm_restrict_square (j+1) _ (hQ.restrict (shell (j+1)))]
    simp only [Real.norm_eq_abs,sq_abs]
    calc
      _ = ∫ x in shell j, 4 * (Q ((2:ℝ) • x))^2 := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hformula]
        ring
      _ = _ := by
        rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume (fun x => Q x^2) (shell j)
          (by norm_num : (0:ℝ) < 2),two_smul_shell]
        norm_num [Space,smul_eq_mul]
        <;> ring
  have hPbd : lpNorm P 2 (μ j) ≤ (3/4 : ℝ)*N (j+1) := by
    apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg)).mp
    rw [hsc,mul_pow]
    nlinarith only [sq_nonneg (N (j+1))]
  have hDbd : lpNorm (P-Q) 2 (μ j) ≤ G j + G (j+1) := by
    apply (sq_le_sq₀ lpNorm_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)).mp
    nlinarith only [hdiff, mul_nonneg (lpNorm_nonneg : 0 ≤ G j) (lpNorm_nonneg : 0 ≤ G (j+1))]
  have hb := (lpNorm_le_lpNorm_add_lpNorm_sub (f := Q) (g := P) (μ := μ j) (hP.restrict (shell j))
    (by norm_num : 1 ≤ (2:ℝ≥0∞))).trans (add_le_add hPbd hDbd)
  have hh := ENNReal.ofReal_le_ofReal hb
  have hcoef : ENNReal.ofReal (3/4 : ℝ) = (3/4 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4)]; norm_num
  change ENNReal.ofReal (N j) ≤ ENNReal.ofReal ((3/4:ℝ)*N (j+1)+(G j+G (j+1))) at hh
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num : 0 ≤ (3/4:ℝ)) lpNorm_nonneg)
      (add_nonneg lpNorm_nonneg lpNorm_nonneg), ENNReal.ofReal_add lpNorm_nonneg lpNorm_nonneg,
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (3/4:ℝ)),hcoef] at hh
  simpa only [N,G,μ,ofReal_lpNorm (hQ.restrict (shell j)),ofReal_lpNorm (hQ.restrict (shell (j+1))),
    ofReal_lpNorm (hG.restrict (shell j)),ofReal_lpNorm (hG.restrict (shell (j+1)))] using hh

/-- The same adjacent-annulus bound holds for the actual radial representative
of every homogeneous potential, with no smoothness restriction. -/
theorem radial_comparison (g : gradientSpace (volume : Measure Space)) (j : ℤ) :
    sectionSize j (radialPotential g) ≤ (3/4 : ℝ≥0∞) * sectionSize (j+1) (radialPotential g) +
      (sectionSize j g.val + sectionSize (j+1) g.val) := by
  let D (i : ℤ) (h : gradientSpace (volume : Measure Space)) := sectionSize i (radialPotential h)
  let V (i : ℤ) (h : gradientSpace (volume : Measure Space)) := sectionSize i h.val
  have hD (i : ℤ) : Continuous (D i) := (continuous_sectionSize i).comp radialPotential_continuous
  have hV (i : ℤ) : Continuous (V i) := (continuous_sectionSize i).comp continuous_subtype_val
  have hp := potentialOf_mem g
  change (potentialOf g,g.val) ∈ closure ((testValue.prod (testGradient volume)).range :
    Set (Potential × Fields (volume : Measure Space))) at hp
  obtain ⟨pairs,hpairs,hlim⟩ := mem_closure_iff_seq_limit.mp hp
  change ∀ n, ∃ φ : ScalarTest, (testValue φ,testGradient volume φ) = pairs n at hpairs
  choose f hf using hpairs
  have hg : Tendsto (fun n => testGradient volume (f n)) atTop (𝓝 g.val) := by
    have hboth : Tendsto (fun n => (testValue (f n),testGradient volume (f n))) atTop
        (𝓝 (potentialOf g,g.val)) := by simpa only [hf] using hlim
    exact (continuous_snd.tendsto (potentialOf g,g.val)).comp hboth
  let w (n : ℕ) : gradientSpace (volume : Measure Space) :=
    ⟨testGradient volume (f n), (Submodule.span ℝ (testGradients volume)).le_topologicalClosure
      (Submodule.subset_span ⟨f n,(f n).contDiff,(f n).hasCompactSupport,testGradient_ae volume (f n)⟩)⟩
  have hw : Tendsto w atTop (𝓝 g) := tendsto_subtype_rng.mpr hg
  apply le_of_tendsto_of_tendsto' ((hD j).continuousAt.tendsto.comp hw)
    ((((ENNReal.continuous_const_mul (ENNReal.div_ne_top (by norm_num : (3:ℝ≥0∞) ≠ ∞) (by norm_num : (4:ℝ≥0∞) ≠ 0))).comp (hD (j+1))).add
      ((hV j).add (hV (j+1)))).continuousAt.tendsto.comp hw)
  intro n
  let φ := f n
  have hpair : (testValue φ, testGradient volume φ) ∈ homogeneousSpace volume :=
    (testValue.prod (testGradient volume)).range.le_topologicalClosure ⟨φ,rfl⟩
  have hv : potentialOf (w n) = testValue φ :=
    (unique_potential volume 1 (by simp) (w n).property).unique (potentialOf_mem (w n)) hpair
  have hq : (radialPotential (w n) : Space → ℝ) =ᵐ[volume] fun x => φ x / ‖x‖ := by
    have hφ : (testValue φ : Space → ℝ) =ᵐ[volume] φ :=
      (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport : MemLp φ 6 volume).coeFn_toLp
    filter_upwards [radialPotential_ae (w n), hφ] with x hx hy
    rw [hx,hv,hy]
  have he (i : ℤ) : D i (w n) = eLpNorm (fun x => φ x / ‖x‖) 2 (volume.restrict (shell i)) :=
    eLpNorm_congr_ae (ae_restrict_of_ae hq)
  have hG (i : ℤ) : V i (w n) = eLpNorm (gradient φ) 2 (volume.restrict (shell i)) :=
    eLpNorm_congr_ae (ae_restrict_of_ae (testGradient_ae volume φ))
  change D j (w n) ≤ _ * D (j+1) (w n) + (V j (w n) + V (j+1) (w n))
  rw [he,he,hG,hG]
  exact test_radial_comparison φ j

end ChaplyginBlowup.Hardy
