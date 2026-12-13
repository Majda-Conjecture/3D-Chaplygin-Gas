import ChaplyginBlowup.SpatialCutoff
import ChaplyginBlowup.AngleEstimate
import ChaplyginBlowup.SeedL2

/-! Verify the leading profile at t = 0 using the cutoff χ₀, the angular profile f_ν, and the scales of the initial perturbation. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Seed

def angularWidth (X : ℝ) : ℝ := (X^(1010:ℕ))⁻¹

private theorem width_range {X : ℝ} (hX : 1 ≤ X) :
    0 < angularWidth X ∧ angularWidth X ≤ 1 := by
  have hp := zero_lt_one.trans_le hX
  exact ⟨inv_pos.mpr (pow_pos hp _), inv_le_one_of_one_le₀ (one_le_pow₀ hX)⟩

def initialComponent (μ X : ℝ) : Space → ℝ → ℝ :=
  component μ X SpatialCutoff.χ₀ (Angle.profile (angularWidth X))

theorem initial_peak (μ : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    deriv (initialComponent μ X 0) 0 = μ * X^(1000:ℕ) := by
  obtain ⟨hν,hν₁⟩ := width_range hX
  have hχ : SpatialCutoff.χ₀ 0 = 1 := SpatialCutoff.cutoff_one (by simp)
  have hd := (Angle.profile_hasDerivAt hν hν₁ 0).const_mul
    (μ * (X^10)⁻¹ * SpatialCutoff.χ₀ (X^1000 • (0:Space)))
  change HasDerivAt (initialComponent μ X 0) _ 0 at hd
  rw [hd.deriv, ← (Angle.profile_hasDerivAt hν hν₁ 0).deriv,
    Angle.profile_slope_zero hν hν₁, smul_zero, hχ, mul_one, angularWidth, inv_inv]
  have hpow : X^(1010:ℕ) = X^10 * X^1000 := by rw [← pow_add]
  have hn : X^10 ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le hX).ne'
  rw [hpow]
  field_simp

/-- One constant C works for all admissible μ and X and all orders of mixed differentiation. -/
theorem initial_mixed_estimates :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ X : ℝ, 0 ≤ μ → 1 ≤ X → ∀ r k : ℕ,
      let f := Angle.profile (angularWidth X)
      let K := μ * C^(r+k+1) * X^(1010*(r+k)) * ((r+k).factorial : ℝ)^2
      (∀ p : Space × ℝ, ‖mixedJet μ X SpatialCutoff.χ₀ f r k p‖ ≤ K) ∧
      eLpNorm (mixedJet μ X SpatialCutoff.χ₀ f r k) 2 (volume.restrict periodSlab) ≤
        ENNReal.ofReal K * (volume cylinder)^(1/2 : ℝ) := by
  obtain ⟨A,hA,ha⟩ := SpatialCutoff.cutoff_gevrey.uniform
  obtain ⟨B,hB,hb⟩ := Angle.exists_profile_constant
  let D := max A B
  have haD : A ≤ D := le_max_left .. 
  have hbD : B ≤ D := le_max_right ..
  have hD := hA.trans haD
  refine ⟨D^2, one_le_pow₀ hD, ?_⟩
  intro μ X hμ hX r k
  obtain ⟨hν,hν₁⟩ := width_range hX
  have hχ : ContDiff ℝ r SpatialCutoff.χ₀ := SpatialCutoff.cutoff_gevrey.smooth.of_le (mod_cast le_top)
  have hχb (y : Space) : ‖iteratedFDeriv ℝ r SpatialCutoff.χ₀ y‖ ≤
      D^(r+1) * (r.factorial : ℝ)^2 := (ha r y).trans (by gcongr)
  have hfb (θ : ℝ) : |iteratedDeriv k (Angle.profile (angularWidth X)) θ| ≤
      D^(k+1) * (k.factorial : ℝ)^2 * (X^1010)^k := by
    have he := hb _ hν hν₁ k θ
    simp only [angularWidth, inv_inv] at he
    exact he.trans (by gcongr)
  have hs : tsupport SpatialCutoff.χ₀ ⊆ Metric.closedBall 0 1 :=
    SpatialCutoff.cutoff_support.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num)))
  exact ⟨fun p => jet_bound μ X D hμ hX hD _ _ r k hχ hχb hfb p.1 p.2,
    jet_L2 μ X D hμ hX hD _ _ r k hχ hs hχb hfb⟩

end ChaplyginBlowup.Seed
