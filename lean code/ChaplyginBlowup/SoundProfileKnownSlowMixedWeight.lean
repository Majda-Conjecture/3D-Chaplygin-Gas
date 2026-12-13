import ChaplyginBlowup.SoundProfileSpatialProductMixedWeight
import ChaplyginBlowup.SoundProfileSlabRemainder

/-! Sum the genuine slow products of the finite order source. This is
the slow part of the integrand used by the actual mean and the transverse
remainder, with the original lower-level index set. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

def closedProfileKnownSlow (T : ℝ) (n : ℕ) (V : ℕ → SoundProfile) (w : SpaceTime × ℝ) : SoundState :=
  ∑ ij ∈ profileLevelPairs 1 (n-1) n, closedProfileSpatialProduct T (V ij.1) (V ij.2) w

theorem meanProfileIntegrandWithin_eq_closedSlow_add {T : ℝ} (n : ℕ)
    (m : SpaceTime → Space) (V : ℕ → SoundProfile) (w : SpaceTime × ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let D (j : ℕ) := fderivWithin ℝ (V j) (S ×ˢ (univ : Set ℝ)) w
    meanProfileIntegrandWithin S n m V w =
      (closedProfileKnownSlow T n V w +
        ∑ ij ∈ profileLevelPairs 2 (n-1) (n+1),
          profileFastProduct (m w.1) (V ij.1 w) (D ij.2 (0,1))) +
        (inner ℝ (m w.1) (V n w).fst • (D 1 (0,1)).fst,0) := rfl

set_option maxHeartbeats 4500000 in
/-- Bound the entire original sum of slow products. Every factor belongs
to an earlier level and the loss is one spatial derivative on the right. -/
theorem closedProfileKnownSlow_mixedWord_le_totalWeight
    {T : ℝ} (hT : 0 < T) {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (n : ℕ) (V : ℕ → SoundProfile) (t : Icc (0:ℝ) T) (m k o₁ o₂ : ℕ) (q : ℝ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (C H : ℕ → ℕ → ℝ) :
    let I := Finset.Icc 1 (n-1)
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    (∀ i ∈ I, ContDiffOn ℝ ∞ (V i) Ω) →
    (∀ i ∈ I, ∀ j ≤ k, 0 ≤ C i j ∧ 0 ≤ H i j) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m, ∀ x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (V i)) j t) x l‖ ≤
        C i j * weight (l+j+o₁) a r) →
    (∀ i ∈ I, ∀ j ≤ k, ∀ l ≤ m+1,
      let J := profileSlabTimeWordJet d q (profileSoundFibre (V i)) j t l
      MemLp J p ν ∧ lpNorm J p ν ≤ H i j * weight (l+j+o₂) a r) →
    let W := profileSoundFibre (closedProfileKnownSlow T n V)
    let J := profileSlabTimeWordJet d q W k t m
    ContDiffOn ℝ ∞ W S ∧ MemLp J p ν ∧ lpNorm J p ν ≤
      (∑ ij ∈ profileLevelPairs 1 (n-1) n, 18 * ∑ j ∈ range (k+1), C ij.1 j * H ij.2 (k-j)) *
        weight (m+k+o₁+o₂+1) a r := by
  intro I Ω S d hV hPositive hUJet hVJet W J
  let pairs := profileLevelPairs 1 (n-1) n
  let term (ij : ℕ × ℕ) := profileSoundFibre (closedProfileSpatialProduct T (V ij.1) (V ij.2))
  let Jf (ij : ℕ × ℕ) := profileSlabTimeWordJet d q (term ij) k t m
  let cap (ij : ℕ × ℕ) := 18 * ∑ j ∈ range (k+1), C ij.1 j * H ij.2 (k-j)
  let wgt := weight (m+k+o₁+o₂+1) a r
  have hTerm (ij : ℕ × ℕ) (hij : ij ∈ pairs) :
      ContDiffOn ℝ ∞ (term ij) S ∧ MemLp (Jf ij) p ν ∧ lpNorm (Jf ij) p ν ≤ cap ij*wgt := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
    exact closedProfileSpatialProduct_mixedWord_le_totalWeight hT hp (V ij.1) (V ij.2)
      t m k o₁ o₂ q ha hr (C ij.1) (H ij.2) (hV ij.1 hi) (hV ij.2 hj)
      (fun j hj' => (hPositive ij.1 hi j hj').1) (fun j hj' => (hPositive ij.2 hj j hj').2)
      (hUJet ij.1 hi) (hVJet ij.2 hj)
  have hW : W = fun z => ∑ ij ∈ pairs, term ij z := by
    funext z
    let w : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
    change soundFibreEquiv (∑ ij ∈ pairs, closedProfileSpatialProduct T (V ij.1) (V ij.2) w) = _
    exact map_sum soundFibreEquiv _ _
  have hReg : ContDiffOn ℝ ∞ W S := by
    rw [hW]
    exact ContDiffOn.sum (fun ij hij => (hTerm ij hij).1)
  have hArray : J = ∑ ij ∈ pairs, Jf ij := by
    change profileSlabTimeWordJet d q W k t m = _
    rw [hW]
    exact profileSlabTimeWordJet_fun_sum hT pairs d q term (fun ij hij => (hTerm ij hij).1) k t m
  have hMem (ij : ℕ × ℕ) (hij : ij ∈ pairs) := (hTerm ij hij).2.1
  refine ⟨hReg,?_⟩
  rw [hArray]
  exact ⟨memLp_finsetSum' _ hMem,
    (lpNorm_sum_le hMem hp).trans ((sum_le_sum fun ij hij => (hTerm ij hij).2.2).trans_eq
      (sum_mul pairs cap wgt).symm)⟩

end ChaplyginBlowup.Acoustic
