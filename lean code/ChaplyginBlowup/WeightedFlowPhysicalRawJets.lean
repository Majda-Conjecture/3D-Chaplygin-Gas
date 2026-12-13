import ChaplyginBlowup.WeightedFlowPhysicalSobolevSlice

/-! Evaluate the actual coordinate tensor using the physical weight outside
the derivative, with the same parameters as the weighted Sobolev slice. -/

noncomputable section

open MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

/-- The coordinate tensor with the weight outside the derivative has the
same class as the weighted Sobolev slice. -/
theorem weightedFlow_physicalRawJet_manuscriptClass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Space → E} (hu : ContDiff ℝ ∞ u)
    {a R C G : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G) :
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let D := ((2:ℝ)^16+6)*C+2
    let H := Real.exp (D*G)
    let A := (2:ℝ)^16*(D*G)
    (∀ m, MemLp (iteratedFDeriv ℝ m u) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m u) 2 μ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    ∀ m : ℕ, let J (x : Space) := orderedWordJet axis u x m
      MemLp J 2 μ ∧ lpNorm J 2 μ ≤ H*weight m A 1 := by
  intro μ D H A hF m J
  obtain ⟨hMem,hNorm⟩ := lpNorm_orderedWordJet_le_frechet hu μ m (hF m).1
  have hC₀ := zero_le_one.trans hC
  have hD : C+1 ≤ D := by
    have hLarge : C ≤ ((2:ℝ)^16+6)*C := le_mul_of_one_le_left hC₀ (by norm_num)
    dsimp only [D]
    linarith only [hLarge]
  have hD₀ : 0 ≤ D := (by linarith only [hC₀] : (0:ℝ) ≤ C+1).trans hD
  let z := (m:ℝ)+1
  have hz : 1 ≤ z := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hz' : (m:ℝ) ≤ G*z^16 := calc
    _ ≤ z := le_add_of_nonneg_right zero_le_one
    _ ≤ z^16 := by simpa only [pow_one] using pow_le_pow_right₀ hz (show (1:ℕ)≤16 by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hG
  have hLog : (m:ℝ)*Real.log 2 ≤ G*z^16 :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans hz'
  refine ⟨hMem,hNorm.trans ((mul_le_mul_of_nonneg_left (hF m).2 (by positivity)).trans ?_)⟩
  have hExp₂ : (2:ℝ)^m = Real.exp ((m:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (manuscriptFlow_orderEnvelope_le_weight hD₀ hG m)
  rw [hExp₂,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hCap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (zero_le_one.trans hG))
    (show 0 ≤ z^16 from by positivity)
  change (m:ℝ)*Real.log 2+C*G*z^16 ≤ D*G*z^16
  nlinarith only [hLog,hCap]

/-- Read both forms of the weighted norm on a single actual field.
The same parameters also control the pointwise coordinate tensor. -/
theorem weightedFlow_physicalSlice_manuscriptClass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Space → E} (hu : ContDiff ℝ ∞ u)
    {a R C G : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hC : 1 ≤ C) (hG : 1 ≤ G) :
    let χ := conjugatingWeight a R
    let μ := densityMeasure fun x => (χ x)^2
    let D := ((2:ℝ)^16+6)*C+2
    let H := Real.exp (D*G)
    let A := (2:ℝ)^16*(D*G)
    let W (k : ℕ) (i : Fin k → Fin 3) := orderedDerivative ((List.ofFn i).map axis) (fun y => χ y • u y)
    (∀ m, MemLp (iteratedFDeriv ℝ m u) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m u) 2 μ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    (∀ m x, χ x*‖iteratedFDeriv ℝ m u x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
    (∀ k i, MemLp (W k i) 2 volume) ∧
    (∀ m, let J (x : Space) := orderedWordJet axis u x m
      MemLp J 2 μ ∧ lpNorm J 2 μ ≤ H*weight m A 1) ∧
    ∀ (m : ℕ) x,
      Real.sqrt (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*∑ i : Fin k → Fin 3, (lpNorm (W k i) 2 volume)^2)+
        χ x*‖orderedWordJet axis u x m‖ ≤ H*weight m A 1 := by
  intro χ μ D H A W hL hP
  have sobolev := weightedFlow_physicalSobolevSlice_manuscriptClass hu ha hR hC hG hL hP
  exact ⟨sobolev.2.2.2.1,weightedFlow_physicalRawJet_manuscriptClass (a := a) (R := R) hu hC hG hL,
    sobolev.2.2.2.2⟩

end ChaplyginBlowup.Acoustic
