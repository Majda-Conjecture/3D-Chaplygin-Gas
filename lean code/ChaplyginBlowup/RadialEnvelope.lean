import ChaplyginBlowup.DyadicShell
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-! Estimate the radial envelope at each dyadic radius by integrating over the preceding dyadic interval. -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped ENNReal
namespace ChaplyginBlowup.Dyadic

theorem weight_square (j : ℤ) : (weight j)^2 = ENNReal.ofReal (radius j) := by
  rw [weight, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt (radius_pos _).le]

/-- Dyadic sum on the half-line, including both arbitrarily small and arbitrarily
large radii. The constant two is the one in the paper. -/
theorem radial_envelope_sum (b : ℝ → ℝ≥0∞) (hb : AntitoneOn b (Ioi 0)) :
    (∑' j : ℤ, ENNReal.ofReal (radius j) * b (radius j)) ≤ 2 * ∫⁻ r in Ioi (0:ℝ), b r := by
  let S (j : ℤ) := Ico (radius (j-1)) (radius j)
  have hm (j : ℤ) : MeasurableSet (S j) := measurableSet_Ico
  have monoR : Monotone radius := fun _ _ hij => zpow_le_zpow_right₀ (by norm_num) hij
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro r hi hj
    change radius (i-1) ≤ r ∧ r < radius i at hi
    change radius (j-1) ≤ r ∧ r < radius j at hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_lt_of_ge ((monoR (by omega : i ≤ j-1)).trans hj.1)) hi.2
    · exact (not_lt_of_ge ((monoR (by omega : j ≤ i-1)).trans hi.1)) hj.2
  have hsub : (⋃ j, S j) ⊆ Ioi (0:ℝ) := by
    intro s hsu
    obtain ⟨j,hs⟩ := mem_iUnion.mp hsu
    exact (radius_pos (j-1)).trans_le hs.1
  have h (j : ℤ) : ENNReal.ofReal (radius j) * b (radius j) ≤ 2 * ∫⁻ r in S j, b r := by
    have hdouble : radius j = 2 * radius (j-1) := by simpa using radius_succ (j-1)
    have hlen : ENNReal.ofReal (radius j) = 2 * volume (S j) := by
      change ENNReal.ofReal (radius j) = 2 * volume (Ico (radius (j-1)) (radius j))
      rw [Real.volume_Ico, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      linarith only [hdouble]
    calc
      _ = 2 * ∫⁻ _ in S j, b (radius j) := by rw [hlen,setLIntegral_const]; ac_rfl
      _ ≤ _ := mul_le_mul_right (setLIntegral_mono' (hm j) (fun s hs =>
        hb ((radius_pos (j-1)).trans_le hs.1) (radius_pos j) hs.2.le)) _
  exact (ENNReal.tsum_le_tsum h).trans (by
    rw [ENNReal.tsum_mul_left,← lintegral_iUnion hm hd]
    exact mul_le_mul_right (lintegral_mono_set hsub) _)

private theorem norm_antitone {B : ℝ → ℝ} (hm : AntitoneOn B (Ioi 0))
    (hp : ∀ r ∈ Ioi 0, 0 ≤ B r) : AntitoneOn (fun r => ‖B r‖ₑ) (Ioi 0) := by
  intro r hr s hs hrs
  change ‖B s‖ₑ ≤ ‖B r‖ₑ
  rw [Real.enorm_of_nonneg (hp s hs),Real.enorm_of_nonneg (hp r hr)]
  exact ENNReal.ofReal_le_ofReal (hm hr hs hrs)

theorem radial_envelope_L1 {B : ℝ → ℝ} (hm : AntitoneOn B (Ioi 0)) (hp : ∀ r ∈ Ioi 0, 0 ≤ B r) :
    (∑' j : ℤ, weight j ^ 2 * ‖B (radius j)‖ₑ) ≤ 2 * eLpNorm B 1 (volume.restrict (Ioi 0)) := by
  simpa only [weight_square,eLpNorm_one_eq_lintegral_enorm] using radial_envelope_sum _ (norm_antitone hm hp)

theorem l2_square_integral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (f : α → E) (μ : Measure α) : (eLpNorm f 2 μ)^2 = ∫⁻ x, ‖f x‖ₑ^2 ∂μ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) (by norm_num))

theorem radial_envelope_L2 {B : ℝ → ℝ} (hm : AntitoneOn B (Ioi 0)) (hp : ∀ r ∈ Ioi 0, 0 ≤ B r) :
    (∑' j : ℤ, (weight j * ‖B (radius j)‖ₑ)^2) ≤ 2 * (eLpNorm B 2 (volume.restrict (Ioi 0)))^2 := by
  have hh : AntitoneOn (fun r => ‖B r‖ₑ^2) (Ioi 0) := by
    intro r hr s hs hrs
    exact pow_le_pow_left' (norm_antitone hm hp hr hs hrs) 2
  simpa only [mul_pow,weight_square,l2_square_integral] using radial_envelope_sum _ hh

/-- Exact decomposition of the spacetime L² norm into the countably many spatial
annuli. The point x=0 is null. -/
theorem shell_square_sum {ι E : Type*} [MeasurableSpace ι] [NormedAddCommGroup E] (τ : Measure ι)
    (U : ι × Space → E) :
    (∑' j : ℤ, (shellL2 τ U j)^2) = (eLpNorm U 2 (τ.prod volume))^2 := by
  have hf : (⋃ j : ℤ, cylinder (ι := ι) j) =ᵐ[τ.prod volume] univ := by
    apply eventuallyEq_univ.mpr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Space))] with p hp
    exact mem_iUnion.mpr (exists_shell hp)
  have hd : Pairwise (Disjoint on (cylinder (ι := ι))) := fun i j hij =>
    (shell_disjoint hij).preimage Prod.snd
  simp only [shellL2,l2_square_integral]
  have hm (j : ℤ) : MeasurableSet (cylinder (ι := ι) j) := measurable_snd (shell_measurable j)
  rw [← lintegral_iUnion hm hd (fun p => ‖U p‖ₑ^2),
    setLIntegral_congr hf,Measure.restrict_univ]

theorem countable_cauchy (a b : ℤ → ℝ≥0∞) :
    (∑' j, a j*b j) ≤ (∑' j, a j^2)^((2:ℝ)⁻¹) * (∑' j, b j^2)^((2:ℝ)⁻¹) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ) Real.HolderConjugate.two_two
    (measurable_of_countable a).aemeasurable (measurable_of_countable b).aemeasurable
  simpa only [Pi.mul_apply,ENNReal.rpow_two,one_div,lintegral_count] using h

end ChaplyginBlowup.Dyadic
