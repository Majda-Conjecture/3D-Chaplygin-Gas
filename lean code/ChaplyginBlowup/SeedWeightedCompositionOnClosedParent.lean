import ChaplyginBlowup.SeedParentCompositionBounds
import ChaplyginBlowup.SeedParentCompositionUniformCost
import ChaplyginBlowup.SeedWeightedClosedSpatialSupClass

/-! Use eq:full-flow-composition on one actual physical field, then pay
the two fixed spatial orders in the weighted embedding. The transported
field can be a velocity, an acceleration, or a matrix column. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

set_option maxHeartbeats 8100000 in
theorem exists_weighted_composition_class_on_closed_parent :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {T a R B Bflow speed H L A c : ℝ} {f : Flow},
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
    1 ≤ H → 1 ≤ L → 0 ≤ A → 0 < c → Real.log H+Real.log L+A ≤ c*(1+B) →
    ∀ F : I → Space → Space, (∀ t, ContDiff ℝ ∞ (F t)) →
    (∀ t m, let J := iteratedFDeriv ℝ m (F t)
      MemLp J 2 ν ∧ lpNorm J 2 ν ≤ H*weight m A L ∧ ∀ x, conjugatingWeight a R x*‖J x‖ ≤ H*weight m A L) →
    ∃ M A' : ℝ, 1 ≤ M ∧ 0 ≤ A' ∧ Real.log M+A' ≤ c₀*(41+c)*(1+C) ∧
      ∀ t m, let J := iteratedFDeriv ℝ m (F t ∘ (Φ t : Space → Space))
        let bound := M*weight m A' 1
        MemLp J 2 ν ∧ lpNorm J 2 ν ≤ bound ∧ ∀ x, conjugatingWeight a R x*‖J x‖ ≤ bound := by
  obtain ⟨cₑ,hcₑ,pointwise⟩ := exists_closed_slices_weighted_pointwise_class (E := Space)
  refine ⟨51*cₑ,by positivity,?_⟩
  intro T a R B Bflow speed H L A c f hT ha hu hR sp state geo smooth cap Φ start ode I ν D radius C
    oneH oneL nonA cpos paid F sF estimates
  obtain ⟨K,oneK,logK,bound⟩ := parent_composition_spatial_bounds hT ha hu hR sp state geo smooth cap
    F sF oneH oneL nonA estimates Φ start ode
  obtain ⟨V,E,oneV,nonE,price,majorant⟩ := uniform_parent_composition_cost
    hT ha hu hR sp oneK logK oneH oneL nonA cpos paid
  obtain ⟨Ψ,sΨ,_,_,_,_,_,unique⟩ := exists_smooth_particles_on_corrected_state hT ha sp state smooth.fst cap
  have composed_smooth (t : I) : ContDiff ℝ ∞ (F t ∘ (Φ t : Space → Space)) := by
    rw [unique Φ start ode t.property]
    exact (sF t).comp (sΨ.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x : Space => ⟨t.property,mem_univ x⟩))
  obtain ⟨M,oneM,logM,out⟩ := pointwise ha hu hR oneV (show (1:ℝ) ≤ 1 from le_rfl) nonE
    (fun t => F t ∘ (Φ t : Space → Space)) composed_smooth
    (fun t m => ⟨(bound t m).1,(bound t m).2.trans (majorant m)⟩)
  have C₀ : 0 ≤ C := by
    have d₀ : 0 ≤ speed*T/R := div_nonneg (mul_nonneg sp hT.le) (zero_le_one.trans hR)
    have d₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
    have hr : 0 ≤ Real.log radius := Real.log_nonneg (Real.one_le_rpow (le_add_of_nonneg_right d₀) ha)
    have ht := Real.log_nonneg (le_add_of_nonneg_right hT.le : 1 ≤ 1+T)
    dsimp only [C]
    linarith only [Real.log_nonneg d₁,le_max_left (0:ℝ) B,le_max_left (0:ℝ) Bflow,ht,hr]
  have allowance : 1 ≤ (41+c)*(1+C) := one_le_mul_of_one_le_of_one_le
    (by linarith only [cpos]) (le_add_of_nonneg_right C₀)
  have compare : 1+Real.log V+Real.log (1:ℝ)+E ≤ 51*(41+c)*(1+C) := by
    rw [Real.log_one]
    linarith only [price,allowance]
  have cost : Real.log M+(E+(1+E)) ≤ 51*cₑ*(41+c)*(1+C) := by
    simp only [Real.log_one,add_zero] at logM compare
    calc
      Real.log M+(E+(1+E)) ≤ cₑ*(1+Real.log V+E) := logM
      _ ≤ cₑ*(51*(41+c)*(1+C)) := mul_le_mul_of_nonneg_left compare hcₑ.le
      _ = 51*cₑ*(41+c)*(1+C) := by ring
  exact ⟨M,_,oneM,by positivity,cost,out⟩

end ChaplyginBlowup.Seed
