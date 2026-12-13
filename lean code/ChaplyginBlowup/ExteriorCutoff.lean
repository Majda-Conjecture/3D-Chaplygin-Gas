import ChaplyginBlowup.SpatialCutoff
import ChaplyginBlowup.MorawetzCurrent

/-! Rescale a fixed compactly supported function to obtain a spatial cutoff equal to one on the ball of radius R. -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic
open SpatialCutoff

def cutoffScale (R : ℝ) : ℝ := (4 * R)⁻¹
def outerCutoff (R : ℝ) (x : Space) : ℝ := χ₀ (cutoffScale R • x)

theorem outerCutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (outerCutoff R) := by
  have hs : ContDiff ℝ ∞ (fun x : Space => cutoffScale R • x) := contDiff_id.const_smul _
  exact cutoff_gevrey.smooth.comp hs

theorem outerCutoff_range (R : ℝ) (x : Space) : outerCutoff R x ∈ Icc (0:ℝ) 1 := cutoff_range _

private theorem norm_rescaled {R : ℝ} (hR : 0 < R) (x : Space) :
    ‖cutoffScale R • x‖ = ‖x‖ / (4 * R) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < cutoffScale R from inv_pos.mpr (by positivity))]
  simp only [cutoffScale,div_eq_mul_inv,mul_comm]

theorem outerCutoff_inner {R : ℝ} (hR : 0 < R) {x : Space} (hx : ‖x‖ ≤ R) : outerCutoff R x = 1 := by
  apply cutoff_one
  rw [norm_rescaled hR]
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

theorem outerCutoff_outer {R : ℝ} (hR : 0 < R) {x : Space} (hx : 2*R ≤ ‖x‖) : outerCutoff R x = 0 := by
  by_contra h
  have hs := cutoff_support (subset_tsupport _ (show cutoffScale R • x ∈ Function.support χ₀ from h))
  rw [Metric.mem_ball,dist_zero_right,norm_rescaled hR] at hs
  linarith [(div_lt_iff₀ (by positivity : 0 < 4*R)).1 hs]

theorem outerCutoff_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (outerCutoff R) := by
  apply (isCompact_closedBall (0:Space) (2*R)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (outerCutoff_outer hR h.le))

theorem outerCutoff_flat {R : ℝ} (hR : 0 < R) (x : Space) (hx : ‖x‖ < R ∨ 2*R < ‖x‖) :
    gradient (outerCutoff R) x = 0 ∧ fderiv ℝ (gradient (outerCutoff R)) x = 0 := by
  have hc : ∃ a : ℝ, outerCutoff R =ᶠ[𝓝 x] fun _ => a := by
    rcases hx with h | h
    · exact ⟨1,(continuous_norm.continuousAt.eventually_lt continuousAt_const h).mono fun y hy => outerCutoff_inner hR hy.le⟩
    · exact ⟨0,(continuousAt_const.eventually_lt continuous_norm.continuousAt h).mono fun y hy => outerCutoff_outer hR hy.le⟩
  obtain ⟨a,ha⟩ := hc
  have hg : gradient (outerCutoff R) =ᶠ[𝓝 x] fun _ => (0:Space) := by
    simpa only [gradient_fun_const'] using ha.gradient
  exact ⟨hg.eq_of_nhds, hg.fderiv_eq.trans (fderiv_const_apply _)⟩

theorem outerCutoff_gradient (R : ℝ) :
    gradient (outerCutoff R) = fun x => cutoffScale R • gradient χ₀ (cutoffScale R • x) := by
  funext x
  change (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ (fun y : Space => χ₀ (cutoffScale R • y)) x) = _
  rw [fderiv_comp_smul,map_smul]
  rfl

/-- One constant controls the first two spatial derivatives at all radii,
including the scale-invariant product needed for homogeneous energy traces. -/
theorem outerCutoff_derivatives :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ x : Space,
      ‖gradient (outerCutoff R) x‖ ≤ C / R ∧
      ‖fderiv ℝ (gradient (outerCutoff R)) x‖ ≤ C / R^2 ∧
      ‖x‖ * ‖gradient (outerCutoff R) x‖ ≤ 2*C := by
  have hk : HasCompactSupport χ₀ :=
    (isCompact_closedBall (0:Space) (1/2)).of_isClosed_subset (isClosed_tsupport _)
      (cutoff_support.trans Metric.ball_subset_closedBall)
  let L := (InnerProductSpace.toDual ℝ Space).symm
  have hg : HasCompactSupport (gradient χ₀) := (hk.fderiv ℝ).comp_left (g := L) (map_zero L)
  have hd := smooth_gradient cutoff_gevrey.smooth
  obtain ⟨M,hM⟩ := hg.exists_bound_of_continuous hd.continuous
  obtain ⟨N,hN⟩ := (hg.fderiv ℝ).exists_bound_of_continuous (hd.continuous_fderiv (by simp))
  let C := max |M| |N| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hCM : M ≤ C := by dsimp [C]; linarith [le_abs_self M,le_max_left |M| |N|]
  have hCN : N ≤ C := by dsimp [C]; linarith [le_abs_self N,le_max_right |M| |N|]
  refine ⟨C,hC,?_⟩
  intro R hR x
  have hs : 0 < cutoffScale R := inv_pos.mpr (by positivity)
  have hsR : cutoffScale R ≤ R⁻¹ := (inv_le_inv₀ (by positivity) hR).2 (by linarith)
  have h₁ : ‖gradient (outerCutoff R) x‖ ≤ C/R := by
    rw [outerCutoff_gradient,norm_smul, Real.norm_eq_abs,abs_of_pos hs,div_eq_mul_inv,mul_comm C]
    exact mul_le_mul hsR ((hM _).trans hCM) (norm_nonneg _) (inv_nonneg.mpr hR.le)
  have h₂ : ‖fderiv ℝ (gradient (outerCutoff R)) x‖ ≤ C/R^2 := by
    have hsmooth : ContDiff ℝ ∞ (fun y : Space => cutoffScale R • y) := contDiff_id.const_smul _
    have hgcomp : DifferentiableAt ℝ (fun y => gradient χ₀ (cutoffScale R • y)) x :=
      (hd.comp hsmooth).differentiable (by simp) x
    rw [outerCutoff_gradient,fderiv_fun_const_smul hgcomp, fderiv_comp_smul, smul_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (mul_pos hs hs),div_eq_mul_inv,← inv_pow,mul_comm C,← sq]
    exact mul_le_mul (pow_le_pow_left₀ hs.le hsR 2) ((hN _).trans hCN) (norm_nonneg _) (by positivity)
  refine ⟨h₁,h₂,?_⟩
  by_cases hx : ‖x‖ ≤ 2*R
  · calc
      _ ≤ (2*R) * (C/R) := mul_le_mul hx h₁ (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  · rw [(outerCutoff_flat hR x (Or.inr (lt_of_not_ge hx))).1,norm_zero,mul_zero]
    positivity

theorem outerCutoff_exhausts (x : Space) : ∀ᶠ n : ℕ in atTop,
    outerCutoff ((n:ℝ)+1) x = 1 ∧ gradient (outerCutoff ((n:ℝ)+1)) x = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : ‖x‖ < (n:ℝ)+1 := by linarith [show (N:ℝ) ≤ (n:ℝ) by exact_mod_cast hn]
  exact ⟨outerCutoff_inner (by positivity) h.le,(outerCutoff_flat (by positivity) x (Or.inl h)).1⟩

end ChaplyginBlowup.Acoustic
