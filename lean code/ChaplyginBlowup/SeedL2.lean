import ChaplyginBlowup.Seed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-! Take the L² norm of the mixed derivatives of the initial profile over one angular period and all of space.
The volume of the spatial support is bounded uniformly for X ≥ 1. -/
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Seed

def periodSlab : Set (Space × ℝ) := univ ×ˢ Icc (-Real.pi) Real.pi
def cylinder : Set (Space × ℝ) := Metric.closedBall 0 1 ×ˢ Icc (-Real.pi) Real.pi

theorem cylinder_compact : IsCompact cylinder := (isCompact_closedBall (0:Space) 1).prod isCompact_Icc
theorem cylinder_volume_finite : volume cylinder < (⊤ : ℝ≥0∞) := cylinder_compact.measure_lt_top

private theorem l2_from_support {E : Type*} [NormedAddCommGroup E] {f : Space × ℝ → E}
    {K : ℝ} (hK : 0 ≤ K) (hf : ∀ y, ‖f y‖ ≤ K)
    (hzero : ∀ y : Space × ℝ, y.1 ∉ Metric.closedBall 0 1 → f y = 0) :
    eLpNorm f 2 (volume.restrict periodSlab) ≤
      ENNReal.ofReal K * (volume cylinder)^(1/2 : ℝ) := by
  have hS : MeasurableSet periodSlab := MeasurableSet.univ.prod measurableSet_Icc
  have hQ : MeasurableSet cylinder := cylinder_compact.isClosed.measurableSet
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS]
  calc
    _ ≤ eLpNorm (cylinder.indicator fun _ : Space × ℝ => K) 2 volume := by
      apply eLpNorm_mono_real
      intro y
      by_cases hy : y ∈ periodSlab
      · rw [indicator_of_mem hy]
        by_cases hB : y.1 ∈ Metric.closedBall (0:Space) 1
        · rw [indicator_of_mem (show y ∈ cylinder from ⟨hB, hy.2⟩)]
          exact hf y
        · have hQ' : y ∉ cylinder := fun h => hB h.1
          simp [hzero y hB, indicator_of_notMem hQ']
      · have hQ' : y ∉ cylinder := fun h => hy ⟨trivial, h.2⟩
        simp [indicator_of_notMem hy, indicator_of_notMem hQ']
    _ = _ := by
      rw [eLpNorm_indicator_const hQ (by norm_num) (by norm_num), Real.enorm_eq_ofReal hK]
      norm_num

def mixedJet (μ X : ℝ) (χ : Space → ℝ) (f : ℝ → ℝ) (r k : ℕ) (p : Space × ℝ) :=
  iteratedFDeriv ℝ r (fun y => iteratedDeriv k (component μ X χ f y) p.2) p.1

theorem jet_L2 (μ X C : ℝ) (hμ : 0 ≤ μ) (hX : 1 ≤ X) (hC : 1 ≤ C)
    (χ : Space → ℝ) (f : ℝ → ℝ) (r k : ℕ) (hχ : ContDiff ℝ r χ)
    (hsupport : tsupport χ ⊆ Metric.closedBall 0 1)
    (hχbound : ∀ y, ‖iteratedFDeriv ℝ r χ y‖ ≤ C^(r+1) * (r.factorial:ℝ)^2)
    (hfbound : ∀ θ, |iteratedDeriv k f θ| ≤ C^(k+1) * (k.factorial:ℝ)^2 * (X^1010)^k) :
    eLpNorm (mixedJet μ X χ f r k) 2 (volume.restrict periodSlab) ≤
      ENNReal.ofReal (μ * (C^2)^(r+k+1) * X^(1010*(r+k)) * ((r+k).factorial:ℝ)^2) *
      (volume cylinder)^(1/2 : ℝ) := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  apply l2_from_support (by positivity)
    (fun p => jet_bound μ X C hμ hX hC χ f r k hχ hχbound hfbound p.1 p.2)
  intro p hp
  rw [jet_eq μ X χ f r k hχ]
  suffices hz : iteratedFDeriv ℝ r χ (X^(1000:ℕ) • p.1) = 0 by rw [hz, smul_zero]
  by_contra hn
  have hscale := hsupport (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := χ) r hn)
  apply hp
  rw [Metric.mem_closedBall, dist_zero_right] at hscale ⊢
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hXp.le _)] at hscale
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hX)).trans hscale

end ChaplyginBlowup.Seed
