import ChaplyginBlowup.ProfileCylinderMeasure
import ChaplyginBlowup.SeedWeightedJetsAtNewRadius

/-! Increasing the radial scale weakens the manuscript's cylinder
weight without changing the physical field or angle measure. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Ray

theorem profileCylinderMeasure_antitone_radius {a R R' : ℝ}
    (ha : 0 ≤ a) (hR : 0 < R) (hRR' : R ≤ R') :
    profileCylinderMeasure a R' ≤ profileCylinderMeasure a R := by
  have hR' := hR.trans_le hRR'
  have ratio : max 1 (R/R') = 1 := max_eq_left ((div_le_one hR').2 hRR')
  unfold profileCylinderMeasure
  apply Measure.prod_mono _ le_rfl
  unfold densityMeasure
  apply withDensity_mono
  refine Eventually.of_forall fun x => ?_
  have weight := Seed.conjugatingWeight_le_of_new_radius ha hR' hR x
  rw [ratio,Real.one_rpow,one_mul] at weight
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Acoustic.conjugatingWeight_pos a R' x).le weight 2)

theorem profileCylinder_memLp_and_norm_of_larger_radius
    {E : Type*} [NormedAddCommGroup E] {F : Space × ℝ → E} {a R R' : ℝ} {p : ℝ≥0∞}
    (ha : 0 ≤ a) (hR : 0 < R) (hRR' : R ≤ R')
    (hF : MemLp F p (profileCylinderMeasure a R)) :
    MemLp F p (profileCylinderMeasure a R') ∧
      lpNorm F p (profileCylinderMeasure a R') ≤ lpNorm F p (profileCylinderMeasure a R) := by
  have smaller := profileCylinderMeasure_antitone_radius ha hR hRR'
  have hF' := hF.mono_measure smaller
  refine ⟨hF',?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff lpNorm_nonneg).mp
  rw [ofReal_lpNorm hF',ofReal_lpNorm hF]
  exact eLpNorm_mono_measure F smaller

end ChaplyginBlowup.Ray
