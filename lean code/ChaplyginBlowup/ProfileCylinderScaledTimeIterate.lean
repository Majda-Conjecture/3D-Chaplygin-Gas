import ChaplyginBlowup.ProfileCylinderScaledTimeBudget

/-! The finite time-grade induction for the actual scaled cylinder
operator. Every application spends one time or angular derivative.
The budget is uniform in the new frequency. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 12500000 in
theorem phaseScaledTimeOperatorWithin_iterate_mixedWord_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T freq A r C H : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hH : 0 ≤ H) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (φ : SpaceTime → ℝ) (F : SpaceTime × ℝ → E) (Q o : ℕ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := transverseLabelAngleAxis
    let a (z : ℝ × (Space × ℝ)) := fderivWithin ℝ φ S (z.1,z.2.1) (1,0)
    let J (u : ℝ × (Space × ℝ) → E) := profileSlabTimeWordJet d 1 u
    let K := 1+3*((Q:ℝ)+1)*‖(lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖*C
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ (t : I) j, j < Q → ∀ l x,
      ‖orderedWordJet d (profileSlabTimeSlice T a j t) x l‖ ≤ C*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ Q → ∀ l, let u := J (cylinderProfile F) j t l
      MemLp u p ν ∧ lpNorm u p ν ≤ H*weight (l+j+o) A r) →
    ∀ i k, k+i ≤ Q → ∀ (t : I) m,
      let P := ((phaseScaledTimeOperatorWithin S freq⁻¹ φ)^[i]) F
      let out := J (cylinderProfile P) k t m
      MemLp out p ν ∧ lpNorm out p ν ≤ K^i*H*weight (m+k+(o+i)) A r := by
  intro I S Ω d a J K hφ hF ha hInput i
  let L : ℝ →L[ℝ] E →L[ℝ] E := lsmul ℝ ℝ
  let P := phaseScaledTimeOperatorWithin (E := E) S freq⁻¹ φ
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hSmooth (n : ℕ) : ContDiffOn ℝ ∞ ((P^[n]) F) Ω := by
    induction n with
    | zero => exact hF
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact phaseScaledTimeOperatorWithin_smooth hs freq⁻¹ hφ ih
  induction i with
  | zero =>
    intro k hk t m
    simpa only [Function.iterate_zero,id_eq,pow_zero,one_mul,Nat.add_zero] using hInput t k (by omega) m
  | succ i ih =>
    intro k hk t m
    dsimp only
    rw [Function.iterate_succ_apply']
    have hHi : 0 ≤ K^i*H := mul_nonneg (pow_nonneg hK _) hH
    have h := phaseScaledTimeOperatorWithin_mixedWord_le (ν := ν) hT hf hA hr hC hHi hp
      φ ((P^[i]) F) t m k (o+i) hφ (hSmooth i)
      (fun j hj l _ x => ha t j (by omega) l x)
      (fun j hj l _ => ih j (by omega) t l)
    refine ⟨h.1,h.2.trans ?_⟩
    have hkQ' : (k:ℝ) ≤ (Q:ℝ) := by exact_mod_cast (show k ≤ Q by omega)
    have hkQ : (k:ℝ)+1 ≤ (Q:ℝ)+1 := by linarith only [hkQ']
    have hCk : 1+3*((k:ℝ)+1)*‖L‖*C ≤ K := by
      unfold K
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkQ (by norm_num)) (norm_nonneg L)) hC)
    rw [show o+i.succ = o+i+1 by omega]
    calc
      _ ≤ K*(K^i*H)*weight (m+k+(o+i+1)) A r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCk hHi) (by unfold weight; positivity)
      _ = _ := by rw [pow_succ']; ring

end ChaplyginBlowup.Acoustic
