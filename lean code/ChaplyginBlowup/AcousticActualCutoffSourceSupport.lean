import ChaplyginBlowup.AcousticCanonicalCutoffSources

/-! The two actual localized source potentials have the original common
compact spatial support, including the ordinary cutoff correction. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

/-- The ordinary cutoff potential and the annular cutoff potential both
vanish outside the support of the actual spatial cutoff. -/
theorem actual_cutoffSource_potentials_supported {R : ℝ}
    (F W U : Variables ℝ) (v : SpaceTime → Space) (t : ℝ) (x : Space)
    (hx : x ∉ tsupport (outerCutoff R)) :
    cutPotentialSource (outerCutoff R) U.potential F.potential v (t,x) = 0 ∧
      (W.spatialCut R).potential (t,x) = 0 := by
  let χ := outerCutoff R
  have hχ : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hGrad : gradient χ x = 0 := by rw [gradient,fderiv_of_notMem_tsupport ℝ hx,map_zero]
  change χ x*F.potential (t,x)+U.potential (t,x)*⟪v (t,x),gradient χ x⟫ = 0 ∧
    χ x*W.potential (t,x) = 0
  simp only [hχ,hGrad,inner_zero_right,zero_mul,mul_zero,add_zero,and_self]

end ChaplyginBlowup.Acoustic
