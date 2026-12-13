import ChaplyginBlowup.SeedWeightedStateClass
import ChaplyginBlowup.DerivativeWeight

/-! The weighted spatial derivative estimate of eq:round7-exact-seed-class
for a single time slice and component, with its actual three-dimensional
Fréchet derivatives and the measure conjugatingWeight² dx. -/

noncomputable section

open MeasureTheory
namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight

def WeightedSpatialJets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a R A r M : ℝ) (U : Space → E) : Prop :=
  ∀ m, let J := iteratedFDeriv ℝ m U
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    let bound := M*weight m A r
    MemLp J 2 ν ∧ lpNorm J 2 ν ≤ bound ∧ ∀ x, conjugatingWeight a R x*‖J x‖ ≤ bound

theorem WeightedSpatialJets.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a R A A' r r' M M' : ℝ} {U : Space → E} (data : WeightedSpatialJets a R A r M U)
    (hA : A ≤ A') (hr : 0 ≤ r) (h : r ≤ r') (hM : 0 ≤ M) (hM' : M ≤ M') :
    WeightedSpatialJets a R A' r' M' U := by
  intro m
  obtain ⟨hm,hn,hp⟩ := data m
  have weights : weight m A r ≤ weight m A' r' := by
    unfold weight
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h m) (sq_nonneg _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (by positivity)))
      (Real.exp_pos _).le (mul_nonneg (pow_nonneg (hr.trans h) _) (sq_nonneg _))
  have cap := mul_le_mul hM' weights (by unfold weight; positivity) (hM.trans hM')
  exact ⟨hm,hn.trans cap,fun x => (hp x).trans cap⟩

end ChaplyginBlowup.Seed
