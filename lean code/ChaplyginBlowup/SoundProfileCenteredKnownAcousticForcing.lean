import ChaplyginBlowup.SoundProfilePretransverseAcousticReadout
import ChaplyginBlowup.SoundProfileTransverseOscillatorySource

/-! The longitudinal source uses the centered `F_n`. Both sums retain
their lower-layer indices while the top fast modulation is removed. -/

noncomputable section

open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Angle

theorem closedProfileKnownForcing_congr {T : ℝ} {n : ℕ} (b : SpaceTime → Space)
    {V W : ℕ → SoundProfile} (h : ∀ i < n, V i = W i) :
    closedProfileKnownForcing T n b V = closedProfileKnownForcing T n b W := by
  funext z
  have lower {l k : ℕ} (hl : 1 ≤ l) {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs l (n-1) k) :
      ij.1 < n ∧ ij.2 < n := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hi).1
    obtain ⟨h₁l,h₁u⟩ := Finset.mem_Icc.mp h₁
    obtain ⟨h₂l,h₂u⟩ := Finset.mem_Icc.mp h₂
    exact ⟨by omega,by omega⟩
  unfold closedProfileKnownForcing closedProfileKnownSlow
  congr 1
  · exact sum_congr rfl (fun ij hi => by rw [h _ (lower le_rfl hi).1,h _ (lower le_rfl hi).2])
  · exact sum_congr rfl (fun ij hi => by
      obtain ⟨hi₁,hi₂⟩ := lower (by decide : 1 ≤ 2) hi
      rw [h _ hi₁,h _ hi₂])

theorem closedProfileKnownForcing_eq_truncatedIntegrand (T : ℝ) (n : ℕ) (b : SpaceTime → Space)
    (V : ℕ → SoundProfile) :
    closedProfileKnownForcing T n b V = meanProfileIntegrandWithin
      (Icc (0:ℝ) T ×ˢ (univ : Set Space)) n b (Function.update V n 0) := by
  let W := Function.update V n 0
  have hKnown := closedProfileKnownForcing_congr (T := T) b (V := V) (W := W)
    (fun i hi => (Function.update_of_ne hi.ne (0 : SoundProfile) V).symm)
  rw [hKnown]
  funext w
  rw [meanProfileIntegrandWithin_eq_closedPhaseProducts]
  dsimp only [closedProfileKnownForcing]
  simp [W,closedProfileVelocityModulation]

/-- The amplitude budget for the centered known forcing can use the
previous-profile oscillatory integrand with the current slot set to zero.
The two sums themselves never use the current slot. -/
theorem profile_centeredKnownForcing_eq_earlierProfiles {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {n : ℕ} (hn : 1 ≤ n) (b : SpaceTime → Space)
    (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let V (i : ℕ) (w : SpaceTime × ℝ) := M i w.1+U i w
    let M₀ := Function.update M n 0
    let U₀ := Function.update U n 0
    let V₀ := Function.update V n (U n)
    let A (F : SoundProfile) (w : SpaceTime × ℝ) := F w-averageOf p (fun θ => F (w.1,θ))
    ContDiffOn ℝ ∞ b S → (∀ i ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    ContDiffOn ℝ ∞ (closedProfileKnownForcing T n b V₀) Ω ∧
    EqOn (A (closedProfileKnownForcing T n b V₀)) (A (profileOscillatoryIntegrand T n b M₀ U₀)) Ω := by
  intro S Ω V M₀ U₀ V₀ A hb hPrev
  let V' (i : ℕ) (w : SpaceTime × ℝ) := M₀ i w.1+U₀ i w
  have hZeros : M₀ n = 0 ∧ U₀ n = 0 := ⟨Function.update_self _ _ _,Function.update_self _ _ _⟩
  have hOld (i : ℕ) (hi : i < n) : M₀ i = M i ∧ U₀ i = U i :=
    ⟨Function.update_of_ne hi.ne _ _,Function.update_of_ne hi.ne _ _⟩
  have hV' : V' = Function.update V₀ n 0 := by
    funext i
    by_cases he : i = n
    · subst i
      rw [Function.update_self]
      funext w
      simp [V',hZeros.1,hZeros.2]
    · rw [Function.update_of_ne he,show V₀ i = V i from Function.update_of_ne he _ _]
      funext w
      dsimp only [V',V]
      rw [show M₀ i = M i from Function.update_of_ne he _ _,show U₀ i = U i from Function.update_of_ne he _ _]
  have hSmooth (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
      ContDiffOn ℝ ∞ (M₀ i) S ∧ ContDiffOn ℝ ∞ (U₀ i) Ω := by
    obtain ⟨hil,hiu⟩ := Finset.mem_Icc.mp hi
    rcases lt_or_eq_of_le hiu with hi' | rfl
    · rw [(hOld i hi').1,(hOld i hi').2]
      exact hPrev i (Finset.mem_Icc.mpr ⟨hil,by omega⟩)
    · rw [hZeros.1,hZeros.2]
      exact ⟨contDiffOn_const,contDiffOn_const⟩
  have hKnown : closedProfileKnownForcing T n b V₀ = meanProfileIntegrandWithin S n b V' := by
    rw [hV']
    exact closedProfileKnownForcing_eq_truncatedIntegrand T n b V₀
  rw [hKnown]
  exact ⟨meanProfileIntegrandWithin_contDiffOn ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hn hb (fun i hi =>
    ((hSmooth i hi).1.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)).add (hSmooth i hi).2),
    profile_centeredIntegrand_eq_oscillatory hT hp hn b M₀ U₀ hb hSmooth⟩

end ChaplyginBlowup.Acoustic
