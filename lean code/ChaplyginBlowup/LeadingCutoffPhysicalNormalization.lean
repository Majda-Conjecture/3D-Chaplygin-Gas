import ChaplyginBlowup.LeadingCutoffPhysicalReadout
import ChaplyginBlowup.ProfileMixedWordBilinearWeight

/-! The physical words at time grade zero use the same packet and the
same normalization as the finite-profile induction. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.Ray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem leadingCutoff_physicalWordJet_zero_eq_normalized_frame_readout
    {T ℓ ν μ α g : ℝ} (hℓ : 0 < ℓ) (hα : α ≠ 0) (hg : g ≠ 0)
    (t : Icc (0 : ℝ) T) {O : Set Space}
    (hBall : Metric.closedBall 0 (ℓ / 2) ⊆ O)
    (Y : ℝ × Space → Space) (u : Space → ℝ → Space)
    (Q : Space → E →L[ℝ] Space) (W : Space → E)
    (hRead : ∀ y ∈ O, Q y (W y) = u y t) :
    let χ := ManuscriptPacketCutoff.scaledSpatialCutoff ℓ
    let f := ManuscriptPacketAngle.profile ν
    let F (p : ℝ × (Space × ℝ)) := f p.2.2 • ((μ * α * χ (Y (p.1, p.2.1))) • u (Y (p.1, p.2.1)) p.1)
    let V (p : Space × ℝ) :=
      (μ * g⁻¹) • Q (Y (t, p.1)) ((χ (Y (t, p.1)) * f p.2) • W (Y (t, p.1)))
    ContDiff ℝ ∞ V → ∀ m,
      profileSlabTimeWordJet transverseLabelAngleAxis (α * g)⁻¹ F 0 t m =
        fun p => orderedWordJet transverseLabelAngleAxis V p m := by
  intro χ f F V hV m
  have hEq : (fun p => (α * g)⁻¹ • F (t, p)) = V := by
    funext p
    let y := Y (t, p.1)
    change (α * g)⁻¹ • (f p.2 • ((μ * α * χ y) • u y t)) =
      (μ * g⁻¹) • Q y ((χ y * f p.2) • W y)
    by_cases hy : y ∈ O
    · rw [map_smul, hRead y hy, smul_smul, smul_smul, smul_smul]
      congr 1
      field_simp [hα, hg] <;> ring
    · have hχ : χ y = 0 := by
        apply Function.notMem_support.mp
        intro h
        apply hy
        apply hBall
        refine Metric.closedBall_subset_closedBall (show 3 * ℓ / 8 ≤ ℓ / 2 by linarith) ?_
        exact (ManuscriptPacketCutoff.scaledSpatialCutoff_properties hℓ).2.2.2 (subset_tsupport χ h)
      simp [hχ]
  have hF_eq : (fun p => F (t, p)) = fun p => (α * g) • V p := by
    funext p
    have hp := congrFun hEq p
    rw [← hp, smul_smul, mul_inv_cancel₀ (mul_ne_zero hα hg), one_smul]
  have hF : ContDiff ℝ ∞ (fun p => F (t, p)) := by
    rw [hF_eq]
    exact hV.const_smul (α * g)
  have hw := orderedWordJet_const_smul transverseLabelAngleAxis (α * g)⁻¹ 1 hF m
  rw [hEq] at hw
  have hSlice : profileSlabTimeSlice T F 0 t = fun p => F (t, p) := by
    funext p
    simp [profileSlabTimeSlice]
  change (fun p => (α * g)⁻¹ • orderedWordJet transverseLabelAngleAxis
    (profileSlabTimeSlice T F 0 t) p m) = _
  rw [hSlice]
  simpa only [one_smul, Pi.smul_def] using hw.symm

end ChaplyginBlowup.Ray
