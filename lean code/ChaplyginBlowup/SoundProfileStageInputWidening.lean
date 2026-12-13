import ChaplyginBlowup.SoundProfileInductivePointwise
import ChaplyginBlowup.ProfileTotalJetRates

/-! Enlarge the derivative comparison weight after choosing the actual mean.
The norms continue to use the original physical weight radius. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup

theorem DerivativeWeight.weight_le_of_parameters {a A r R : ℝ} (hA : a ≤ A)
    (hr : 0 ≤ r) (hR : r ≤ R) (m : ℕ) :
    weight m a r ≤ weight m A R := by
  have hR₀ := hr.trans hR
  unfold weight
  gcongr

namespace Ray

open DerivativeWeight

theorem ProfileTotalJetBound.mono_weight {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T a A r R : ℝ} {N N' p : ℕ} {u : ℝ × D → E} {H : ℕ → ℝ}
    (h : ProfileTotalJetBound T u N p a r H) (hA : a ≤ A) (hr : 0 ≤ r) (hR : r ≤ R)
    (hN : N' ≤ N) (hH : ∀ j ≤ N', 0 ≤ H j) : ProfileTotalJetBound T u N' p A R H := by
  intro t j hj x m
  exact (h t j (hj.trans hN) x m).trans
    (mul_le_mul_of_nonneg_left (weight_le_of_parameters hA hr hR (m+j+p)) (hH j hj))

end Ray

namespace Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 8200000 in
theorem profileMean_insert_closedWords {T w R A r A₁ r₁ Cap : ℝ} (hT : 0 < T)
    (hA : A ≤ A₁) (hr : 0 ≤ r) (hR : r ≤ r₁) (hCap : 0 ≤ Cap)
    {n q : ℕ} (M : ℕ → SpaceTime → SoundState) (Mn : SpaceTime → SoundState) (Hm : ℕ → ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let d := transverseLabelAngleAxis
    let Mnext := Function.update M n Mn
    let Hnext := Function.update Hm n (fun _ => Cap)
    let J (W : SpaceTime → SoundState) (t : I) (j m : ℕ) :=
      profileSlabTimeWordJet d 1 (profileSoundFibre (W ∘ Prod.fst)) j t m
    (∀ i j, 0 ≤ Hm i j) →
    ContDiffOn ℝ ∞ Mn S → (∀ i ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (M i) S) →
    (∀ (t : I) j, j ≤ q → ∀ m, let jm := J Mn t j m
      let b := Cap*weight (m+j) A₁ r₁
      MemLp jm 2 (profileCylinderMeasure w R) ∧ lpNorm jm 2 (profileCylinderMeasure w R) ≤ b ∧
      MemLp jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm jm ∞ (profileCylinderMeasure 0 R) ≤ b) →
    (∀ i ∈ Finset.Icc 1 (n-1), ∀ (t : I) j, j ≤ q → ∀ m, let jm := J (M i) t j m
      let b := Hm i j*weight (m+j) A r
      MemLp jm 2 (profileCylinderMeasure w R) ∧ lpNorm jm 2 (profileCylinderMeasure w R) ≤ b ∧
      MemLp jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm jm ∞ (profileCylinderMeasure 0 R) ≤ b) →
    (∀ i j, 0 ≤ Hnext i j) ∧
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (Mnext i) S) ∧
    ∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ q → ∀ m, let jm := J (Mnext i) t j m
      let b := Hnext i j*weight (m+j) A₁ r₁
      MemLp jm 2 (profileCylinderMeasure w R) ∧ lpNorm jm 2 (profileCylinderMeasure w R) ≤ b ∧
      MemLp jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm jm ∞ (profileCylinderMeasure 0 R) ≤ b ∧
      ∀ x, ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (Mnext i ∘ Prod.fst)) j t) x m‖ ≤ b := by
  intro I S d Mnext Hnext J hHm hMn hOld hMnB hOldB
  have hPrevious {i : ℕ} (hi : i ∈ Finset.Icc 1 n) (he : i ≠ n) : i ∈ Finset.Icc 1 (n-1) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hlo,by omega⟩
  have hH (i j : ℕ) : 0 ≤ Hnext i j := by
    by_cases hi : i=n
    · subst i
      rw [show Hnext n = fun _ => Cap from Function.update_self _ _ _]
      exact hCap
    · rw [show Hnext i = Hm i from Function.update_of_ne hi _ _]
      exact hHm i j
  have hSmooth (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (Mnext i) S := by
    by_cases he : i=n
    · subst i
      rw [show Mnext n = Mn from Function.update_self _ _ _]
      exact hMn
    · rw [show Mnext i = M i from Function.update_of_ne he _ _]
      exact hOld i (hPrevious hi he)
  refine ⟨hH,hSmooth,?_⟩
  intro i hi t j hj m jm b
  have hJet : MemLp jm 2 (profileCylinderMeasure w R) ∧ lpNorm jm 2 (profileCylinderMeasure w R) ≤ b ∧
      MemLp jm ∞ (profileCylinderMeasure 0 R) ∧ lpNorm jm ∞ (profileCylinderMeasure 0 R) ≤ b := by
    change MemLp (J (Mnext i) t j m) 2 (profileCylinderMeasure w R) ∧
      lpNorm (J (Mnext i) t j m) 2 (profileCylinderMeasure w R) ≤ Hnext i j*weight (m+j) A₁ r₁ ∧
      MemLp (J (Mnext i) t j m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J (Mnext i) t j m) ∞ (profileCylinderMeasure 0 R) ≤ Hnext i j*weight (m+j) A₁ r₁
    by_cases he : i=n
    · subst i
      rw [show Mnext n = Mn from Function.update_self _ _ _,show Hnext n = fun _ => Cap from Function.update_self _ _ _]
      exact hMnB t j hj m
    · rw [show Mnext i = M i from Function.update_of_ne he _ _,show Hnext i = Hm i from Function.update_of_ne he _ _]
      obtain ⟨h₂,hb₂,h₀,hb₀⟩ := hOldB i (hPrevious hi he) t j hj m
      have hSize := mul_le_mul_of_nonneg_left (weight_le_of_parameters hA hr hR (m+j)) (hHm i j)
      exact ⟨h₂,hb₂.trans hSize,h₀,hb₀.trans hSize⟩
  have hF : ContDiffOn ℝ ∞ (Mnext i ∘ Prod.fst) (S ×ˢ (univ : Set ℝ)) :=
    (hSmooth i hi).comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hPoint := norm_profileSlabTimeWordJet_le_of_periodic_lpNorm_top hT
    (profileSoundFibre (Mnext i ∘ Prod.fst)) (profileSoundFibre_contDiffOn hF)
    (fun _ _ _ => rfl) t j m 1 hJet.2.2.1 hJet.2.2.2
  exact ⟨hJet.1,hJet.2.1,hJet.2.2.1,hJet.2.2.2,fun x =>
    by simpa only [profileSlabTimeWordJet,one_smul] using hPoint x⟩

end Acoustic
end ChaplyginBlowup
