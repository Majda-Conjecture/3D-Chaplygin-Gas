import ChaplyginBlowup.SeedWeightedSpatialJets
import ChaplyginBlowup.CoordinateJetNorm
import ChaplyginBlowup.SmoothSpatialL2Jets
import ChaplyginBlowup.SpatialWeakOrderLimit

/-! The spatial Sobolev membership in Proposition 6.5 follows from
the true weighted jets of the same state and particle displacements. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed
open Acoustic Sobolev

/-- Integer spatial Sobolev membership of a specified field expressed
by its distributional derivative representatives. -/
def HasSpatialSobolevOrder {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : Space → E) (n : ℕ) : Prop :=
  ∃ U : List Space → HilbertSpatialL2 E, HasSpatialWeakDerivativesTo n U ∧
    ∀ l : List Space, l.length ≤ n → (U l : Space → E) =ᵐ[volume] orderedDerivative l F

theorem WeightedSpatialJets.exists_spatial_weak_derivatives
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a R A r H : ℝ} {F : Space → E} (ha : 0 ≤ a) (smooth : ContDiff ℝ ∞ F)
    (data : WeightedSpatialJets a R A r H F) (n : ℕ) :
    HasSpatialSobolevOrder F n := by
  let μ : Measure Space := volume
  let ν := densityMeasure fun x => conjugatingWeight a R x^2
  have withWeight : μ ≤ ν := calc
    μ = μ.withDensity 1 := withDensity_one.symm
    _ ≤ ν := withDensity_mono (Eventually.of_forall fun x : Space => by
      have h : 1 ≤ conjugatingWeight a R x := by
        unfold conjugatingWeight
        exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
          (div_nonneg ha (by norm_num))
      change (1:ℝ≥0∞) ≤ ENNReal.ofReal (conjugatingWeight a R x^2)
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_le_ofReal (one_le_pow₀ (n := 2) h)))
  apply exists_weakSpatialJets_of_smooth smooth n
  apply orderedDerivative_memLp_of_spatial_coordinates smooth
  intro l _
  have fj : MemLp (iteratedFDeriv ℝ l.length F) 2 μ := MemLp.mono_measure withWeight (data l.length).1
  have bound (x : Space) : ‖orderedDerivative (l.map axis) F x‖ ≤ ‖iteratedFDeriv ℝ l.length F x‖ := by
    simpa only [List.ofFn_get,coordinateJet] using norm_coordinateJet_le_iteratedFDeriv smooth l.length l.get x
  have measure :
      AEStronglyMeasurable (orderedDerivative (l.map axis) F) μ :=
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (l.map axis) smooth.contDiffOn)).continuous.aestronglyMeasurable
  exact fj.mono measure (Eventually.of_forall bound)

end ChaplyginBlowup.Seed
