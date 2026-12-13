import ChaplyginBlowup.SoundProfileLongitudinalStep

/-! The coefficient of the actual residual only reads the profiles
and their first derivatives at a point. This lets the closed-time
representative replace an open-slab primitive in the same expansion. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap
open scoped Topology

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 17500000 in
theorem soundProfileCoefficient_eqOn_congr_prefix {Ω : Set (SpaceTime × ℝ)} (hΩ : IsOpen Ω)
    {N k : ℕ} {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V W : ℕ → SoundProfile}
    (h : ∀ j ≤ k+1, EqOn (V j) (W j) Ω) :
    EqOn (soundProfileCoefficient N k Z φ V) (soundProfileCoefficient N k Z φ W) Ω := by
  intro w hw
  have hD (j : ℕ) (hj : j ≤ k+1) : fderiv ℝ (V j) w = fderiv ℝ (W j) w :=
    (show V j =ᶠ[𝓝 w] W j from Filter.mem_of_superset (hΩ.mem_nhds hw) (h j hj)).fderiv_eq
  have hV (j : ℕ) (hj : j ≤ k+1) : V j w = W j w := h j hj hw
  let A (U : ℕ → SoundProfile) (j : ℕ) : SoundState :=
    let Y := profileFastJet (U j) w (fderiv ℝ φ w.1)
    Y (1,0)+soundSpaceOperator (Z w.1) Y
  let L (U : ℕ → SoundProfile) (ij : ℕ × ℕ) :=
    soundSpaceOperator (U ij.1 w) (profileSlowJet (U ij.2) w)
  let H (U : ℕ → SoundProfile) (ij : ℕ × ℕ) :=
    soundSpaceOperator (U ij.1 w) (profileFastJet (U ij.2) w (fderiv ℝ φ w.1))
  have h₁ : (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j = k), profileLinearized Z (V j) w) =
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j = k), profileLinearized Z (W j) w := by
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ k+1 := by have := (mem_filter.mp hj).2; omega
    simp only [profileLinearized,profileSlowJet,hV j hj',hD j hj']
  have h₂ : (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j-1 = k), A V j) =
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j-1 = k), A W j := by
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ k+1 := by have := (mem_filter.mp hj).2; omega
    simp only [A,profileFastJet,profileAngleDerivative,hD j hj']
  have hPair {m : ℕ} {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs 1 N m) : ij.1 ≤ m ∧ ij.2 ≤ m := by
    have hj : ij.1+ij.2 = m := (mem_filter.mp hi).2
    omega
  have h₃ : (∑ ij ∈ profileLevelPairs 1 N k, L V ij) =
      ∑ ij ∈ profileLevelPairs 1 N k, L W ij := by
    apply sum_congr rfl
    intro ij hij
    obtain ⟨hi,hj⟩ := hPair hij
    simp only [L,profileSlowJet,hV _ (by omega : ij.1 ≤ k+1),hD _ (by omega : ij.2 ≤ k+1)]
  have h₄ : (∑ ij ∈ profileLevelPairs 1 N (k+1), H V ij) =
      ∑ ij ∈ profileLevelPairs 1 N (k+1), H W ij := by
    apply sum_congr rfl
    intro ij hij
    obtain ⟨hi,hj⟩ := hPair hij
    simp only [H,profileFastJet,profileAngleDerivative,hV _ hi,hD _ hj]
  change (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j = k), profileLinearized Z (V j) w)+
    (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j-1 = k), A V j)+
    (∑ ij ∈ profileLevelPairs 1 N k, L V ij)+(∑ ij ∈ profileLevelPairs 1 N (k+1), H V ij) =
    (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j = k), profileLinearized Z (W j) w)+
    (∑ j ∈ (Finset.Icc 1 N).filter (fun j => j-1 = k), A W j)+
    (∑ ij ∈ profileLevelPairs 1 N k, L W ij)+(∑ ij ∈ profileLevelPairs 1 N (k+1), H W ij)
  rw [h₁,h₂,h₃,h₄]

end ChaplyginBlowup.Acoustic
