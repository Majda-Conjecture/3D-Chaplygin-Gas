import ChaplyginBlowup.ProfileCylinderMeasure

/-! Increasing the mean inverse's spatial radius preserves the actual
profile cylinder integrability and its original numerical caps. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

theorem conjugatingWeight_antitone_radius {a r R : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hR : r ≤ R) (x : Space) :
    conjugatingWeight a R x ≤ conjugatingWeight a r x := by
  apply Real.rpow_le_rpow
  case h₁ => gcongr
  all_goals positivity

end ChaplyginBlowup.Acoustic

namespace ChaplyginBlowup.Ray
open Acoustic

theorem profileCylinderMeasure_antitone_radius {a r R : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hR : r ≤ R) :
    profileCylinderMeasure a R ≤ profileCylinderMeasure a r := by
  refine Measure.prod_mono (withDensity_mono (ae_of_all _ fun x =>
    ENNReal.ofReal_le_ofReal ?_)) le_rfl
  exact pow_le_pow_left₀ (conjugatingWeight_pos a R x).le
    (conjugatingWeight_antitone_radius ha hr hR x) 2

/-- The same function retains its original cap when only the spatial
weight radius increases; no new Sobolev membership is assumed. -/
theorem profileCylinder_memLp_lpNorm_of_larger_radius
    {E : Type*} [NormedAddCommGroup E] {F : Space × ℝ → E}
    {a r R : ℝ} {p : ℝ≥0∞} (ha : 0 ≤ a) (hr : 0 < r) (hR : r ≤ R)
    (hF : MemLp F p (profileCylinderMeasure a r)) :
    MemLp F p (profileCylinderMeasure a R) ∧
      lpNorm F p (profileCylinderMeasure a R) ≤ lpNorm F p (profileCylinderMeasure a r) := by
  have hm := profileCylinderMeasure_antitone_radius ha hr hR
  refine ⟨hF.mono_measure hm,?_⟩
  rw [← toReal_eLpNorm (hF.mono_measure hm).aestronglyMeasurable,
    ← toReal_eLpNorm hF.aestronglyMeasurable]
  exact ENNReal.toReal_mono hF.eLpNorm_ne_top (eLpNorm_mono_measure F hm)

end ChaplyginBlowup.Ray
