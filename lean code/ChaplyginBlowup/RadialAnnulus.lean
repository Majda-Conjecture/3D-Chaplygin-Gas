import ChaplyginBlowup.RayHardyStep
import ChaplyginBlowup.DyadicShell
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Convert integrals along rays to integrals over spatial annuli. A unit interval of dilation parameters involves only two adjacent annuli. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Pointwise ENNReal
namespace ChaplyginBlowup.Hardy
open ChaplyginBlowup.Dyadic Helmholtz

private theorem shell_scaled_subset (j : ℤ) {s : ℝ} (hs : s ∈ Icc 1 2) :
    s • shell j ⊆ shell j ∪ shell (j+1) := by
  rintro y ⟨x,hx,rfl⟩
  have hp : 0 ≤ s := zero_le_one.trans hs.1
  have hn : ‖s • x‖ = s*‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
  have hlo : radius j ≤ ‖s • x‖ := hx.1.trans (by rw [hn]; exact le_mul_of_one_le_left (norm_nonneg x) hs.1)
  have hup : ‖s • x‖ < radius ((j+1)+1) := by
    rw [hn,radius_succ]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hx.2 (by norm_num))
  by_cases h : ‖s • x‖ < radius (j+1)
  · exact Or.inl ⟨hlo,h⟩
  · exact Or.inr ⟨le_of_not_gt h,hup⟩

theorem two_smul_shell (j : ℤ) : (2:ℝ) • shell j = shell (j+1) := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2:ℝ) ≠ 0)]
  change (radius j ≤ ‖(2:ℝ)⁻¹ • y‖ ∧ ‖(2:ℝ)⁻¹ • y‖ < radius (j+1)) ↔
    (radius (j+1) ≤ ‖y‖ ∧ ‖y‖ < radius ((j+1)+1))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),radius_succ (j+1),radius_succ j]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem scaled_energy (j : ℤ) {s : ℝ} (hs : s ∈ Icc 1 2) {f : Space → ℝ}
    (hi : Integrable f volume) (hp : ∀ x, 0 ≤ f x) :
    (∫ x in shell j, f (s • x)) ≤ (∫ x in shell j, f x) + ∫ x in shell (j+1), f x := by
  have hpos : 0 < s := zero_lt_one.trans_le hs.1
  rw [Measure.setIntegral_comp_smul_of_pos volume f (shell j) hpos]
  simp only [Space, finrank_euclideanSpace_fin,smul_eq_mul]
  have h₁ : (s^3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs.1)
  have h₂ := setIntegral_mono_set (t := shell j ∪ shell (j+1)) hi.integrableOn
    (Eventually.of_forall hp) (shell_scaled_subset j hs).eventuallyLE
  exact (mul_le_of_le_one_left (integral_nonneg hp) h₁).trans (h₂.trans_eq
    (setIntegral_union (shell_disjoint (by omega : j ≠ j+1)) (shell_measurable _) hi.integrableOn hi.integrableOn))

theorem radial_step_energy (φ : ScalarTest) (j : ℤ) :
    (∫ x in shell j, ((φ ((2:ℝ) • x) - φ x) / ‖x‖)^2) ≤
      (∫ x in shell j, ‖gradient φ x‖^2) + ∫ x in shell (j+1), ‖gradient φ x‖^2 := by
  let f (x : Space) := ‖gradient φ x‖^2
  let U := Ioc (1:ℝ) 2
  have hf : Continuous f := (((InnerProductSpace.toDual ℝ Space).symm.continuous.comp
    (φ.contDiff.continuous_fderiv (by simp))).norm.pow 2)
  have hi : Integrable f volume := (memLp_two_iff_integrable_sq_norm
    (gradient_memLp (μ := volume) φ.contDiff φ.hasCompactSupport).1).mp
    (gradient_memLp (μ := volume) φ.contDiff φ.hasCompactSupport)
  let P (p : Space × ℝ) := f (p.2 • p.1)
  have hP : Continuous P := hf.comp (continuous_snd.smul continuous_fst)
  have hpc : Integrable P ((volume.restrict (shell j)).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    apply (hP.continuousOn.integrableOn_compact ((isCompact_closedBall (0:Space) (radius (j+1))).prod
      (isCompact_Icc (a := (1:ℝ)) (b := 2)))).mono_set
    intro p hp
    exact ⟨by simpa using (le_of_lt hp.1.2 : ‖p.1‖ ≤ radius (j+1)), ⟨hp.2.1.le,hp.2.2⟩⟩
  let A := (∫ x in shell j, f x) + ∫ x in shell (j+1), f x
  have h12 : (1:ℝ) ≤ 2 := by norm_num
  calc
    _ ≤ ∫ x in shell j, ∫ s in U, f (s • x) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hpc.integral_prod_left
        (Eventually.of_forall fun x => by
          simpa only [intervalIntegral.integral_of_le h12] using radial_step_sq φ x)
    _ = ∫ s in U, ∫ x in shell j, f (s • x) := integral_integral_swap (f := fun x s => f (s • x)) hpc
    _ ≤ ∫ _ in U, A := by
      apply integral_mono_ae hpc.integral_prod_right (integrableOn_const (by rw [show U = Ioc (1:ℝ) 2 by rfl, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (1:ℝ)) (b := 2))] with s hs
      exact scaled_energy j ⟨hs.1.le,hs.2⟩ hi fun _ => sq_nonneg _
    _ = _ := by
      simp [U,A,f,Real.volume_real_Ioc_of_le h12] <;> norm_num

end ChaplyginBlowup.Hardy
