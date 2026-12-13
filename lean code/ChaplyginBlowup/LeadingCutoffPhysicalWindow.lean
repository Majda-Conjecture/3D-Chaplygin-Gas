import ChaplyginBlowup.LeadingCutoffPhysicalNormalization

/-! The two spatial word bounds required by the finite-profile induction,
at every time of the same physical packet's closed window. -/

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev DerivativeWeight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 18000000 in
theorem leadingCutoff_closedPhysicalZeroGrade_of_coordinate
    {T ℓ ν μ α a R Δ J : ℝ} (hℓ : 0 < ℓ) (hν : 0 < ν) (hν₁ : ν ≤ 1)
    (hμ : 0 ≤ μ) (hα : α ≠ 0) (ha : 0 ≤ a) (hR : 0 < R)
    (g : Trace T ℝ) (hg : ∀ t, g t ≠ 0)
    (X Y : ℝ × Space → Space)
    (hX : ∀ t : Icc (0 : ℝ) T, ContDiff ℝ 1 (fun y => X (t, y)))
    (hY : ∀ t : Icc (0 : ℝ) T, ContDiff ℝ ∞ (fun y => Y (t, y)))
    (hYX : ∀ t : Icc (0 : ℝ) T, LeftInverse (fun y => Y (t, y)) (fun y => X (t, y)))
    (hXY : ∀ t : Icc (0 : ℝ) T, LeftInverse (fun y => X (t, y)) (fun y => Y (t, y)))
    (hDisp : ∀ (t : Icc (0 : ℝ) T) y, ‖X (t, y) - y‖ ≤ Δ)
    (hDet : ∀ (t : Icc (0 : ℝ) T) y, |(fderiv ℝ (fun x => X (t, x)) y).det| ≤ J)
    {A rY rQ rU D CQ HU : ℝ} (hA : 0 ≤ A) (hrY : 1 ≤ rY) (hrQ : 0 ≤ rQ) (hrU : 0 ≤ rU)
    (hD : 0 ≤ D) (hCQ : 0 ≤ CQ) (hHU : 0 ≤ HU)
    (hYJet : ∀ (t : Icc (0 : ℝ) T) m, 0 < m → ∀ y,
      ‖iteratedFDeriv ℝ m (fun x => Y (t, x)) y‖ ≤ D * weight m A rY)
    {O : Set Space} (hO : IsOpen O) (hBall : Metric.closedBall 0 (ℓ / 2) ⊆ O)
    (Q : Space → Trace T (E →L[ℝ] Space)) (W : Space → Trace T E)
    (u : Space → ℝ → Space)
    (hQ : ∀ t : Icc (0 : ℝ) T, ContDiffOn ℝ ∞ (fun y => Q y t) O)
    (hW : ∀ t : Icc (0 : ℝ) T, ContDiffOn ℝ ∞ (fun y => W y t) O)
    (hRead : ∀ y ∈ O, ∀ t : Icc (0 : ℝ) T, Q y t (W y t) = u y t) :
    let χ := ManuscriptPacketCutoff.scaledSpatialCutoff ℓ
    let f := ManuscriptPacketAngle.profile ν
    let μ₂ := transverseWeightedLabelAngleMeasure ℓ a R
    let μTop := transverseLabelAngleMeasure ℓ
    let U (t : Icc (0 : ℝ) T) (z : Space × ℝ) := (χ z.1 * f z.2) • W z.1 t
    (∀ (t : Icc (0 : ℝ) T) m (z : transverseLabelAngleRegion ℓ),
      ‖orderedWordJet transverseLabelAngleAxis (fun p : Space × ℝ => Q p.1 t) z.val m‖ ≤
        CQ * weight m A rQ) →
    (∀ (t : Icc (0 : ℝ) T) m,
      let w (z : transverseLabelAngleRegion ℓ) := (g t)⁻¹ • orderedWordJet transverseLabelAngleAxis (U t) z.val m
      MemLp w 2 μ₂ ∧ MemLp w ∞ μTop ∧ lpNorm w 2 μ₂ + lpNorm w ∞ μTop ≤ HU * weight m A rU) →
    let F (p : ℝ × (Space × ℝ)) :=
      f p.2.2 • ((μ * α * χ (Y (p.1, p.2.1))) • u (Y (p.1, p.2.1)) p.1)
    let C := (1 + Δ / R)^(2 * a) * J
    let R₀ := 2 * (rY * ((D + 1) * (4 * max rQ rU) + 2) * Real.exp A)
    let H₀ := (Real.sqrt C + 1) * (3 * CQ * (μ * HU))
    ∀ (t : Icc (0 : ℝ) T) m,
      let w := profileSlabTimeWordJet transverseLabelAngleAxis (α * g t)⁻¹ F 0 t m
      MemLp w 2 (profileCylinderMeasure a R) ∧
      lpNorm w 2 (profileCylinderMeasure a R) ≤ H₀ * weight m A R₀ ∧
      MemLp w ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm w ∞ (profileCylinderMeasure 0 R) ≤ H₀ * weight m A R₀ := by
  intro χ f μ₂ μTop U hQJet hUJet F C R₀ H₀ t m w
  have hInput (n : ℕ) :
      let w' (z : transverseLabelAngleRegion ℓ) :=
        (μ * (g t)⁻¹) • orderedWordJet transverseLabelAngleAxis (U t) z.val n
      MemLp w' 2 μ₂ ∧ MemLp w' ∞ μTop ∧
        lpNorm w' 2 μ₂ + lpNorm w' ∞ μTop ≤ (μ * HU) * weight n A rU := by
    intro w'
    let j (z : transverseLabelAngleRegion ℓ) := (g t)⁻¹ • orderedWordJet transverseLabelAngleAxis (U t) z.val n
    have he : w' = μ • j := funext fun _ => mul_smul _ _ _
    obtain ⟨hTwo, hTop, hb⟩ := hUJet t n
    rw [he]
    refine ⟨hTwo.const_smul μ, hTop.const_smul μ, ?_⟩
    simp only [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hμ, ← mul_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hμ
  obtain ⟨hV, _, hNorm⟩ := leadingCutoff_physicalWordWeight_of_coordinate (hY t) (hX t)
    (hYX t) (hXY t) hℓ hν hν₁ ha hR (hDisp t) (hDet t) hA hrY hrQ hrU hD hCQ (mul_nonneg hμ hHU)
    (hYJet t) hO hBall (fun y => Q y t) (fun y => W y t) (μ * (g t)⁻¹)
    (hQ t) (hW t) (hQJet t) hInput
  have he := leadingCutoff_physicalWordJet_zero_eq_normalized_frame_readout hℓ hα (hg t) t hBall
    Y u (fun y => Q y t) (fun y => W y t) (fun y hy => hRead y hy t) hV m
  dsimp only [w]
  change profileSlabTimeWordJet transverseLabelAngleAxis (α * g t)⁻¹ F 0 t m = _ at he
  rw [he]
  obtain ⟨h₂, hTop, hSum⟩ := hNorm m
  exact ⟨h₂, (le_add_of_nonneg_right lpNorm_nonneg).trans hSum,
    hTop, (le_add_of_nonneg_left lpNorm_nonneg).trans hSum⟩

end ChaplyginBlowup.Ray
