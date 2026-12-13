import ChaplyginBlowup.SeedParentMapUniformSpatialClass
import ChaplyginBlowup.SeedInverseTimeClassFromSpatial

/-! Both inverse time derivatives belong to the weighted spatial class
of the very same parent, with a uniform logarithmic allowance. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

set_option maxHeartbeats 6200000 in
theorem exists_inverse_position_time_class_on_parent :
    ∃ c : ℝ, 0 < c ∧ ∀ {T U a R B Bflow speed : ℝ} {f : Flow},
    0 < T → T ≤ U → 0 ≤ a → a ≤ 3/2 → 1 ≤ R → 0 ≤ speed →
    WeightedSeedStateClass f U a R B → HasSeedFlowDistortion f U Bflow →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) →
    ∀ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) →
    (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => Φ s x) (f.v t (Φ t x)) (Icc 0 T) (t:ℝ)) →
    let I := Icc (0:ℝ) T
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    let radius := (1+speed*T/R)^a
    let D := max 1 ‖spatialMatrixAction‖ * max 1 ‖spatialOperatorEntries‖
    let C := 10+Real.log D+max 0 B+max 0 Bflow+Real.log (1+T)+Real.log radius
    ∃ H K A : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ A ∧ Real.log H+Real.log K+A ≤ c*(1+C) ∧
      ∀ (t : I) (m : ℕ),
        let Y₁ := iteratedFDeriv ℝ m (fun x => derivWithin (fun s => (Φ s).symm x) I (t:ℝ))
        let Y₂ := iteratedFDeriv ℝ m (fun x => derivWithin (derivWithin (fun s => (Φ s).symm x) I) I (t:ℝ))
        let W := H*weight m A K
        (MemLp Y₁ 2 ν ∧ lpNorm Y₁ 2 ν ≤ W ∧ ∀ x, conjugatingWeight a R x*‖Y₁ x‖ ≤ W) ∧
        (MemLp Y₂ 2 ν ∧ lpNorm Y₂ 2 ν ≤ W ∧ ∀ x, conjugatingWeight a R x*‖Y₂ x‖ ≤ W) := by
  obtain ⟨c₁,hc₁,space⟩ := exists_parent_map_uniform_spatial_class
  obtain ⟨c₂,hc₂,rates⟩ := exists_inverse_position_time_class_from_spatial
  refine ⟨c₂*(1+c₁),by positivity,?_⟩
  intro T U a R B Bflow speed f ht sub ha hu hr sp state geo smooth cap Φ start ode I ν radius D C
  obtain ⟨M,A,oneM,nonA,cost,jets⟩ := space ht sub ha hu hr sp state geo smooth cap Φ start ode
  let stateT := (restrict_parent_state_and_flow state geo sub).1
  obtain ⟨Ψ,_,inverseSmooth,_,_,_,_,unique⟩ :=
    exists_smooth_particles_on_corrected_state ht ha sp stateT smooth.fst cap
  have smoothY : ContDiffOn ℝ ∞ (fun z : SpaceTime => (Φ z.1).symm z.2) (I ×ˢ (univ : Set Space)) :=
    inverseSmooth.congr fun z hz => congrArg (fun X : Space ≃ₜ Space => X.symm z.2) (unique Φ start ode hz.1)
  obtain ⟨H,K,E,oneH,oneK,nonE,price,out⟩ := rates ht ha oneM nonA
    (show (1:ℝ) ≤ 1 from le_rfl) stateT smooth Φ smoothY ode (fun t j x => (jets (j+1) (Nat.zero_lt_succ _) t x).2)
  have B_le : B ≤ C := by
    have a₀ := div_nonneg (mul_nonneg sp ht.le) (zero_le_one.trans hr)
    have D₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
    have rd : 0 ≤ Real.log radius := Real.log_nonneg (Real.one_le_rpow (le_add_of_nonneg_right a₀) ha)
    have td : 0 ≤ Real.log (1+T) := Real.log_nonneg (le_add_of_nonneg_right ht.le)
    dsimp only [C]
    linarith only [Real.log_nonneg D₁,rd,td,le_max_right (0:ℝ) B,le_max_left (0:ℝ) Bflow]
  have gain : 1+B+Real.log M+Real.log (1:ℝ)+A ≤ (1+c₁)*(1+C) := by
    rw [Real.log_one]
    nlinarith only [B_le,cost]
  refine ⟨H,K,E,oneH,oneK,nonE,price.trans ?_,out⟩
  exact (mul_le_mul_of_nonneg_left gain hc₂.le).trans_eq (by ring)

end ChaplyginBlowup.Seed
