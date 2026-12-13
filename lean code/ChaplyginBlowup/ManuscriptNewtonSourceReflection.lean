import ChaplyginBlowup.ManuscriptNewtonCoefficientTrace

/-! Reflection of the exact forcing of the Chapter 3 weak inverse follows
from the odd/even trial and the original physical residual. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 10500000 in
theorem manuscriptNewtonForce_reflection_of_closed_trial {T a R : ℝ}
    (c c' f : SpaceTime → ℝ) (v F : SpaceTime → Space) (D : SlabEnergy T)
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (hEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (hOdd : ∀ t ∈ Icc (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x))
    (hForce : ∀ (t : Icc (0:ℝ) T) x, (F (t,x),f (t,x)) = -soundResidual v c (t,x))
    (hExt : EqOn c' c (Icc 0 T ×ˢ (univ : Set Space)))
    (hD : (D : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      fun z => energyPairMap ((c' z)⁻¹^2*(conjugatingWeight a R z.2*f z),conjugatingWeight a R z.2 • F z)) :
    soundSlabReflection T D = D := by
  have hD₀ := manuscriptNewtonDensitySource_ae_of_eqOn c c' f F D hExt hD
  exact weightedDensitySource_reflection_of_neg_soundResidual c f v F D
    (fun t ht => hEven t (Ioo_subset_Icc_self ht))
    (fun t ht => hOdd t (Ioo_subset_Icc_self ht))
    (fun z _ => hc.differentiable (by norm_num) z)
    (fun z _ => hv.differentiable (by norm_num) z)
    (fun z hz => hForce ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2) hD₀

end ChaplyginBlowup.Acoustic
