import ChaplyginBlowup.SeedAccelerationOnParentMaps
import ChaplyginBlowup.SeedParentCompositionUniformCost

/-! The first line of `eq:flow-time-chain`, with all spatial orders of the
actual acceleration. The weight of the Jacobian and the material source is
paid in the common logarithmic budget of `eq:physical-flow-class`. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

set_option maxHeartbeats 10000000 in
theorem exists_parent_acceleration_spatial_class :
    ∃ c : ℝ, 0 < c ∧ ∀ {T a R B Bflow speed : ℝ} {f : Flow},
    0 < T → 0 ≤ a → a ≤ 3/2 → 1 ≤ R → 0 ≤ speed →
    WeightedSeedStateClass f T a R B → HasSeedFlowDistortion f T Bflow →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) →
    ∀ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) →
    (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => Φ s x) (f.v t (Φ t x)) (Icc 0 T) (t:ℝ)) →
    let I := Icc (0:ℝ) T
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    let D := max 1 ‖spatialMatrixAction‖ * max 1 ‖spatialOperatorEntries‖
    let radius := (1+speed*T/R)^a
    let C := 10+Real.log D+max 0 B+max 0 Bflow+Real.log (1+T)+Real.log radius
    ∃ V A' : ℝ, 1 ≤ V ∧ 0 ≤ A' ∧ Real.log V+A' ≤ c*(1+C) ∧
      ∀ (t : I) (r : ℕ),
        let acc (x : Space) := derivWithin (derivWithin (fun s => Φ s x) I) I (t:ℝ)
        let tensor := iteratedFDeriv ℝ r acc
        MemLp tensor 2 ν ∧ lpNorm tensor 2 ν ≤ V*weight r A' 1 := by
  obtain ⟨c,hc,raw⟩ := exists_particle_acceleration_bounds_on_parent_maps
  refine ⟨50*(41+c),by positivity,?_⟩
  intro T a R B Bflow speed f ht ha hu hr sp state flow smooth cap Φ start ode I ν D radius C
  obtain ⟨K,H,L,A,oneK,logK,oneH,oneL,nonA,material,bound⟩ :=
    raw ht ha hu hr sp state flow smooth cap Φ start ode
  obtain ⟨V,E,oneV,nonE,price,majorant⟩ :=
    uniform_parent_composition_cost ht ha hu hr sp oneK logK oneH oneL nonA hc material
  refine ⟨V,E,oneV,nonE,price,fun t r => ?_⟩
  exact ⟨(bound t r).1,(bound t r).2.trans (majorant r)⟩

end ChaplyginBlowup.Seed

