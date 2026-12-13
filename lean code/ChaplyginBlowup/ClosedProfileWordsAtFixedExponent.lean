import ChaplyginBlowup.OuterScheduleWithFixedProfileReadout
import ChaplyginBlowup.SoundProfileClosedCostInduction

/-! Apply the finite-order exponent of the schedule to the physical
mean and the amplitude-normalized oscillating words of the same prefix. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight

theorem ClosedSoundProfilePrefix.words_at_fixed_profile_exponent
    {T a R U UA level Ξ shift : ℝ} {N n : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
    {φ : SpaceTime → ℝ} {amp : Icc (0 : ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading)
    (cost : P.CommonCostBound U UA) (hLevel : 0 ≤ level) (hΞ : 1 ≤ Ξ)
    (hu : U ≤ level * Ξ) (ha : UA ≤ level * Ξ) (readout : ℕ) (operations : ℝ) :
    let k := Seed.outerPacketProfileReadoutOrder 0 readout N shift
    let form := Seed.outerProfileFormExponent readout N shift level operations
    let paid (u v : ℝ) := max 1 operations * u ≤ Real.exp (form * Ξ) ∧
      max 1 operations * v ≤ Real.exp (form * Ξ)
    (∀ i ∈ Finset.Icc 1 (n - 1), ∀ (t : Icc (0 : ℝ) T) j, j ≤ finiteProfileTimeGrade N i →
      ∀ m, m + j ≤ k →
        let J := profileSlabTimeWordJet transverseLabelAngleAxis (1 : ℝ)⁻¹
          (profileSoundFibre (P.mean i ∘ Prod.fst)) j t m
        MemLp J 2 (profileCylinderMeasure a R) ∧ MemLp J ∞ (profileCylinderMeasure 0 R) ∧
          paid (lpNorm J 2 (profileCylinderMeasure a R)) (lpNorm J ∞ (profileCylinderMeasure 0 R))) ∧
    (∀ i ∈ Finset.Icc 1 n, ∀ (t : Icc (0 : ℝ) T) j,
      j ≤ finiteProfileTimeGrade N i + (if i = n then 1 else 0) →
      ∀ m, m + j ≤ k →
        let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹
          (profileSoundFibre (P.oscillation i)) j t m
        MemLp J 2 (profileCylinderMeasure a R) ∧ MemLp J ∞ (profileCylinderMeasure 0 R) ∧
          paid (lpNorm J 2 (profileCylinderMeasure a R)) (lpNorm J ∞ (profileCylinderMeasure 0 R))) := by
  intro k form paid
  have hOps : 0 ≤ max 1 operations := zero_le_one.trans (le_max_left _ _)
  have hR := cost.2.1.trans (Real.exp_le_exp.mpr hu)
  have hA : P.A ≤ level * Ξ := (le_add_of_nonneg_left zero_le_one).trans (cost.1.trans ha)
  have formPays : Seed.fixedProfileReadoutExponent k level operations ≤ form :=
    (le_max_right _ _).trans (le_max_right _ _)
  have pay {word : ℕ} (hw : word ≤ k) {cap value : ℝ} (hc : cap ≤ Real.exp U)
      (hv : value ≤ cap * weight word P.A P.r) :
      max 1 operations * value ≤ Real.exp (form * Ξ) := by
    have wPos : 0 ≤ weight word P.A P.r := by
      unfold weight
      exact mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans P.radius_one_le) _) (sq_nonneg _))
        (Real.exp_nonneg _)
    calc
      _ ≤ max 1 operations * (Real.exp (level * Ξ) * weight word P.A P.r) :=
        mul_le_mul_of_nonneg_left (hv.trans
          (mul_le_mul_of_nonneg_right (hc.trans (Real.exp_le_exp.mpr hu)) wPos)) hOps
      _ = max 1 operations * Real.exp (level * Ξ) * weight word P.A P.r := (mul_assoc _ _ _).symm
      _ ≤ Real.exp (Seed.fixedProfileReadoutExponent k level operations * Ξ) :=
        Seed.fixed_profile_weight_readout hw hLevel hΞ (zero_le_one.trans P.radius_one_le) hR hA operations
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right formPays (zero_le_one.trans hΞ))
  constructor
  · intro i hi t j hj m hm J
    obtain ⟨member₂, bound₂, memberTop, boundTop⟩ := P.mean_bounds i hi t j hj m
    have cap := (cost.2.2 i ((Finset.mem_Icc.mp hi).2.trans (Nat.sub_le n 1)) j).1
    exact ⟨member₂, memberTop, pay hm cap bound₂, pay hm cap boundTop⟩
  · intro i hi t j hj m hm J
    obtain ⟨member₂, bound₂, memberTop, boundTop⟩ := P.oscillation_bounds i hi t j hj m
    have cap := (cost.2.2 i (Finset.mem_Icc.mp hi).2 j).2
    exact ⟨member₂, memberTop, pay hm cap bound₂, pay hm cap boundTop⟩

end ChaplyginBlowup.Acoustic
