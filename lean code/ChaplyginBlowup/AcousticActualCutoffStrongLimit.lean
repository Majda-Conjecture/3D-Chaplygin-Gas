import ChaplyginBlowup.SobolevCutoffLimit
import ChaplyginBlowup.AcousticPotentialLocal

/-! Removal of the actual spatial cutoff in the original spacetime L²
fields, including the same homogeneous potential over radius. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 1500000 in
/-- The actual weak solution, cut by the manuscript spatial cutoffs,
converges in pressure, physical weak gradient, and potential over radius. -/
theorem Variables.Sobolev.spatialCut_l2_error_zero {τ : Measure ℝ} [SFinite τ]
    {U : Variables ℝ} (hU : U.Sobolev τ)
    (hp : MemLp U.p 2 (τ.prod volume)) (hq : MemLp U.q 2 (τ.prod volume)) :
    let μ := τ.prod (volume : Measure Space)
    let V (n : ℕ) := U.spatialCut ((2:ℝ)^n)
    Tendsto (fun n => eLpNorm (fun z => (V n).p z-U.p z) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun z => (V n).q z-U.q z) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun z => (V n).radial z-U.radial z) 2 μ) atTop (𝓝 0) := by
  intro μ V
  have hr := hU.radial_memLp hq
  have hI := (((memLp_two_iff_integrable_sq_norm hp.1).mp hp).add
    ((memLp_two_iff_integrable_sq_norm hq.1).mp hq)).add ((memLp_two_iff_integrable_sq_norm hr.1).mp hr)
  have hSize : MemLp U.size 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hU.size_meas).mpr
    apply hI.congr
    exact Eventually.of_forall fun z => by
      rw [Pi.add_apply,Pi.add_apply,Real.norm_eq_abs (U.p z),Real.norm_eq_abs (U.radial z),sq_abs,sq_abs]
      change _ = ‖U.size z‖^2
      rw [Real.norm_of_nonneg (show 0 ≤ U.size z from Real.sqrt_nonneg _)]
      exact (Real.sq_sqrt (show 0 ≤ (U.p z)^2+‖U.q z‖^2+(U.radial z)^2 by positivity)).symm
  have hχ (n : ℕ) : AEStronglyMeasurable (fun z : ℝ × Space => outerCutoff ((2:ℝ)^n) z.2) μ :=
    ((outerCutoff_smooth _).continuous.comp continuous_snd).aestronglyMeasurable
  have hGrad (n : ℕ) : AEStronglyMeasurable (fun z : ℝ × Space => gradient (outerCutoff ((2:ℝ)^n)) z.2) μ :=
    ((smooth_gradient (outerCutoff_smooth _)).continuous.comp continuous_snd).aestronglyMeasurable
  have hP (n : ℕ) : AEStronglyMeasurable (fun z => (V n).p z-U.p z) μ :=
    ((hχ n).mul hU.p_meas).sub hU.p_meas
  have hQ (n : ℕ) : AEStronglyMeasurable (fun z => (V n).q z-U.q z) μ :=
    (((hχ n).smul hU.q_meas).add (hU.potential_meas.smul (hGrad n))).sub hU.q_meas
  have he (n : ℕ) (z : ℝ × Space) : (V n).radial z = outerCutoff ((2:ℝ)^n) z.2*U.radial z := by
    simp only [V,Variables.spatialCut,Variables.radial,mul_div_assoc]
  have hRad (n : ℕ) : AEStronglyMeasurable (fun z => (V n).radial z-U.radial z) μ := by
    simp only [he]
    exact ((hχ n).mul hU.radial_meas).sub hU.radial_meas
  obtain ⟨C,hC,hBound⟩ := Variables.cutError_bound
  let W (z : ℝ × Space) := C*U.size z
  have hW : MemLp W 2 μ := hSize.const_mul C
  have hErr (n : ℕ) (z : ℝ × Space) :
      ‖(V n).p z-U.p z‖ + ‖(V n).q z-U.q z‖ ≤ ‖W z‖ := by
    change |(V n).p z-U.p z| + ‖(V n).q z-U.q z‖ ≤ _
    have h := hBound U ((2:ℝ)^n) (by positivity) z
    have h₀ : 0 ≤ Variables.cutError U ((2:ℝ)^n) z := add_nonneg (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg h₀] at h
    rw [Real.norm_of_nonneg (show 0 ≤ W z from mul_nonneg hC.le (Real.sqrt_nonneg _))]
    exact h
  have hEventually (z : ℝ × Space) : ∀ᶠ n : ℕ in atTop,
      (V n).p z = U.p z ∧ (V n).q z = U.q z ∧ (V n).radial z = U.radial z := by
    have hR : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [hR.eventually_gt_atTop ‖z.2‖] with n hn
    have hc := outerCutoff_inner (show 0 < (2:ℝ)^n by positivity) hn.le
    have hg := (outerCutoff_flat (show 0 < (2:ℝ)^n by positivity) z.2 (Or.inl hn)).1
    rw [he,hc,one_mul]
    simp [V,Variables.spatialCut,hc,hg]
  refine ⟨l2_vanish_dominated hP hW.2.ne (fun n => Eventually.of_forall fun z =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hErr n z))
      (Eventually.of_forall fun z => (hEventually z).mono fun _ hn => sub_eq_zero.mpr hn.1),
    l2_vanish_dominated hQ hW.2.ne (fun n => Eventually.of_forall fun z =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hErr n z))
      (Eventually.of_forall fun z => (hEventually z).mono fun _ hn => sub_eq_zero.mpr hn.2.1),?_⟩
  apply l2_vanish_dominated hRad hr.2.ne
  · intro n
    exact Eventually.of_forall fun z => by
      have hz := outerCutoff_range ((2:ℝ)^n) z.2
      rw [he,show outerCutoff ((2:ℝ)^n) z.2*U.radial z-U.radial z =
        (outerCutoff ((2:ℝ)^n) z.2-1)*U.radial z by ring,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
        (abs_nonneg _)).trans_eq (one_mul _)
  · exact Eventually.of_forall fun z => (hEventually z).mono fun _ hn => sub_eq_zero.mpr hn.2.2

end ChaplyginBlowup.Acoustic
