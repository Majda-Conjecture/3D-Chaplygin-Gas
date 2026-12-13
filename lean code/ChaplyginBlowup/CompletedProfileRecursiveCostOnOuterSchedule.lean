import ChaplyginBlowup.ClosedProfileWordsAtFixedExponent

/-! Use the stopping index of the actual finite-profile cost induction
and the number of retained spatial norm terms when selecting the outer
orders. In this sum the last mean is zero and the last acoustic
oscillation has its extra time grade. -/

noncomputable section
open Set Finset Filter MeasureTheory
open scoped Topology ENNReal
namespace ChaplyginBlowup.Acoustic
open Ray

/-- Each retained mean or oscillation contributes its weighted second
norm and its supremum norm. -/
def retainedProfileWordCount (N : ℕ) : ℝ :=
  2*(((Finset.Icc 1 (N-1)).card:ℝ)+((Finset.Icc 1 N).card:ℝ))

def ClosedSoundProfilePrefix.retainedWordNormSum
    {T a R : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    {lead : SoundProfile} (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    (t : Icc (0:ℝ) T) (j m : ℕ) : ℝ :=
  let size (A : SoundProfile) (scale : ℝ) :=
    let J := profileSlabTimeWordJet transverseLabelAngleAxis scale (profileSoundFibre A) j t m
    lpNorm J 2 (profileCylinderMeasure a R)+lpNorm J ∞ (profileCylinderMeasure 0 R)
  (∑ i ∈ Finset.Icc 1 (N-1), size (P.mean i ∘ Prod.fst) (1:ℝ)⁻¹)+
    ∑ i ∈ Finset.Icc 1 N, size (P.oscillation i) (amp t)⁻¹

/-- Read the output of the spatial-leading profile construction. Its
majorant is evaluated at N−2. Both norms are summed over the actual
retained fields, including the third time word of the terminal oscillation. -/
theorem ClosedSoundProfilePrefix.retained_word_sum_at_recursive_cost
    {T a R Cmajor Ξ ΞA shift : ℝ} {N degree : ℕ} {X normal : SpaceTime → Space}
    {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    (hN : 2 ≤ N) (hMajor : 1 ≤ Cmajor) (hΞ : 1 ≤ Ξ) (hΞA : ΞA ≤ Ξ)
    (readout : ℕ) (otherOperations : ℝ) :
    let level := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
    let operations := max (retainedProfileWordCount N) otherOperations
    let form := Seed.outerProfileFormExponent readout N shift level operations
    P.CommonCostBound (level*Ξ) (level*ΞA) →
    ∀ (t : Icc (0:ℝ) T) {j m : ℕ}, j ≤ 3 →
      m+j ≤ Seed.outerPacketProfileReadoutOrder 0 readout N shift →
      P.retainedWordNormSum t j m ≤ Real.exp (form*Ξ) := by
  intro level operations form cost t j m time width
  have hlevel : 0 ≤ level := zero_le_one.trans (one_le_finiteSoundProfileLevelMajorant hMajor N degree (N-2))
  obtain ⟨means,oscillations⟩ := P.words_at_fixed_profile_exponent (shift := shift) cost hlevel hΞ
    le_rfl (mul_le_mul_of_nonneg_left hΞA hlevel) readout operations
  let M := max 1 operations
  let cap := Real.exp (form*Ξ)
  let s := Finset.Icc 1 (N-1)
  let o := Finset.Icc 1 N
  let size (A : SoundProfile) (scale : ℝ) :=
    let J := profileSlabTimeWordJet transverseLabelAngleAxis scale (profileSoundFibre A) j t m
    lpNorm J 2 (profileCylinderMeasure a R)+lpNorm J ∞ (profileCylinderMeasure 0 R)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have single {norm : ℝ} (h : M*norm ≤ cap) : norm ≤ cap/M :=
    (le_div_iff₀ hM).mpr ((mul_comm norm M).le.trans h)
  have twice {v w : ℝ} (h : M*v ≤ cap ∧ M*w ≤ cap) : v+w ≤ 2*(cap/M) :=
    (add_le_add (single h.1) (single h.2)).trans_eq (two_mul _).symm
  have meanOne (i : ℕ) (hi : i ∈ s) : size (P.mean i ∘ Prod.fst) (1:ℝ)⁻¹ ≤ 2*(cap/M) := by
    have idx := (Finset.mem_Icc.mp hi).2
    have grade : j ≤ finiteProfileTimeGrade N i := by unfold finiteProfileTimeGrade; omega
    exact twice (means i hi t j grade m width).2.2
  have oscOne (i : ℕ) (hi : i ∈ o) : size (P.oscillation i) (amp t)⁻¹ ≤ 2*(cap/M) := by
    have idx := (Finset.mem_Icc.mp hi).2
    have grade : j ≤ finiteProfileTimeGrade N i+(if i = N then 1 else 0) := by
      unfold finiteProfileTimeGrade
      split <;> omega
    exact twice (oscillations i hi t j grade m width).2.2
  have sumBound (S : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i ∈ S, f i ≤ 2*(cap/M)) :
      (∑ i ∈ S, f i) ≤ (S.card:ℝ)*(2*(cap/M)) := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum h)
  change (∑ i ∈ s, size (P.mean i ∘ Prod.fst) (1:ℝ)⁻¹)+(∑ i ∈ o, size (P.oscillation i) (amp t)⁻¹) ≤ cap
  calc
    _ ≤ (s.card:ℝ)*(2*(cap/M))+(o.card:ℝ)*(2*(cap/M)) :=
      add_le_add (sumBound s _ meanOne) (sumBound o _ oscOne)
    _ = retainedProfileWordCount N*(cap/M) := by unfold retainedProfileWordCount; dsimp only [s,o]; ring
    _ ≤ M*(cap/M) := mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (div_nonneg (Real.exp_nonneg _) hM.le)
    _ = cap := by field_simp

end ChaplyginBlowup.Acoustic

namespace ChaplyginBlowup.Seed
open Acoustic

/-- A single schedule covers the real finite-profile sums at every
selected order. Other compositions can be entered with their own costs. -/
theorem exists_schedule_with_recursive_profile_word_sums
    {D initial shift Cmajor : ℝ} (hD : 0 < D) (hShift : 0 ≤ shift) (hMajor : 1 ≤ Cmajor)
    (degree q₀ : ℕ) (base N : ℕ → ℕ) (C : ℕ → ℝ) (packet stage other : ℕ → ℕ → ℝ)
    (hC : ∀ p, 0 ≤ C p) (hN : ∀ p, 2 ≤ N p)
    {First : ℕ → ℝ → Prop} {Next : ℕ → ℕ → ℝ → Prop}
    (first : ∀ p, q₀ ≤ p → ∀ᶠ μ : ℝ in 𝓝[>] 0, First p μ)
    (next : ∀ q p, q₀ ≤ p → p ≤ q → ∀ᶠ u : ℝ in atTop, Next p q u) :
    let level (n : ℕ) := finiteSoundProfileLevelMajorant Cmajor n degree (n-2)
    let r (p : ℕ) := outerPacketProfileReadoutOrder (base p) p (N p) shift
    let operations (k n : ℕ) := max (retainedProfileWordCount n) (other k n)
    let form (p : ℕ) := outerProfileFormExponent (r p) (N p) shift (level (N p)) (operations (r p) (N p))
    ∃ Lpkt : ℕ → ℝ, (∀ p, max 1 (packet (N p) p) ≤ Lpkt p) ∧
      let L := outerManuscriptFiniteOrderCost q₀ C Lpkt form r
      ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
        let q := outerManuscriptDerivativeOrder z q₀ L
        initial ≤ z ∧ Monotone q ∧ Tendsto q atTop atTop ∧ First (q 0) μ ∧
        ∀ n, let p := q n
          Next p (q (n+1)) (outerFastScale z n) ∧ stage p (N p) ≤ L p ∧
          L p ≤ Real.sqrt (Real.sqrt (outerFastScale z n)) ∧
          ∀ {T a R Ξ ΞA : ℝ} {X normal : SpaceTime → Space} {K : Set Space}
            {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
            (P : ClosedSoundProfilePrefix T a R (N p) (N p) X normal K old φ amp lead),
            1 ≤ Ξ → ΞA ≤ Ξ → P.CommonCostBound (level (N p)*Ξ) (level (N p)*ΞA) →
            ∀ (t : Icc (0:ℝ) T) {j m : ℕ}, j ≤ 3 → m+j ≤ r p →
              P.retainedWordNormSum t j m ≤ Real.exp (L p*Ξ) := by
  intro level r operations form
  have positive (n : ℕ) : 0 ≤ level n := zero_le_one.trans
    (one_le_finiteSoundProfileLevelMajorant hMajor n degree (n-2))
  obtain ⟨Lpkt,cover,admitted⟩ := exists_common_schedule_with_fixed_profile_readout
    (initial := initial) hD hShift q₀ base N C level packet stage operations hC positive first next
  refine ⟨Lpkt,cover,?_⟩
  intro L
  filter_upwards [admitted] with μ chosen
  intro z q
  obtain ⟨initialBound,mono,grows,beginning,read⟩ := chosen
  refine ⟨initialBound,mono,grows,beginning,?_⟩
  intro n p
  obtain ⟨pair,_,_,stageBound,profileBound,upper,_⟩ := read n
  refine ⟨pair,stageBound,upper,?_⟩
  intro T a R Ξ ΞA X normal K old φ amp lead P hΞ hΞA cost t j m hj hm
  have width := hm.trans (outerPacketProfileReadoutOrder_spec 0 (r p) (N p) hShift).2.1
  have actual := P.retained_word_sum_at_recursive_cost (shift := shift) (hN p) hMajor hΞ hΞA
    (r p) (other (r p) (N p)) cost t hj width
  have formOne : 1 ≤ form p := le_max_left _ _
  have shifted : (1:ℝ) ≤ ((r p:ℝ)+1)^16 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg (r p)))
  have bound : form p ≤ L p := (le_add_of_nonneg_left zero_le_one).trans
    ((le_mul_of_one_le_right (add_nonneg zero_le_one (zero_le_one.trans formOne)) shifted).trans profileBound)
  exact actual.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right bound (zero_le_one.trans hΞ)))

end ChaplyginBlowup.Seed
