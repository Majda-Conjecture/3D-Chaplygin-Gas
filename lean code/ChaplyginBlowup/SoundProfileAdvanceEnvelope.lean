import ChaplyginBlowup.SoundProfileFinitePrefixAdvance
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Preserve the common logarithmic bounds through the actual prefix
update, including the sum of the incoming and transverse arrays. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Acoustic

/-- Read the cost of one actual successor from the equalities returned by
`ClosedSoundProfilePrefix.advance`. Earlier levels retain their bounds. -/
theorem ClosedSoundProfilePrefix.advance_envelope {T a R U V UA VA : ℝ} {N n : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading)
    (Q : ClosedSoundProfilePrefix T a R N (n+1) X normal K old φ amp leading)
    {DM AM DK AK rK DP AP rP : ℝ} (hUV : U ≤ V) (hAUV : UA ≤ VA)
    (hPA : 1+P.A ≤ UA) (hPr : P.r ≤ Real.exp U)
    (hP : ∀ i ≤ n, ∀ j, P.meanCap i j ≤ Real.exp U ∧ P.oscillationCap i j ≤ Real.exp U)
    (hAM : 1+AM ≤ VA) (hAK : 1+AK ≤ VA) (hAP : 1+AP ≤ VA)
    (hrK : rK ≤ Real.exp V) (hrP : rP ≤ Real.exp V)
    (hDM : DM ≤ Real.exp V) (hDK : DK ≤ Real.exp V) (hDP : DP ≤ Real.exp V)
    (hQA : Q.A = max P.A (max AM (max AK AP))) (hQr : Q.r = max P.r (max rK rP))
    (hQM : Q.meanCap = Function.update (Function.update P.meanCap n (fun _ => DM)) (n+1) 0)
    (hQU : Q.oscillationCap = Function.update (Function.update P.oscillationCap n
      (fun j => P.oscillationCap n j+DK)) (n+1) (fun _ => DP)) :
    1+Q.A ≤ VA ∧ Q.r ≤ Real.exp V ∧
      ∀ i ≤ n+1, ∀ j, Q.meanCap i j ≤ Real.exp (V+1) ∧ Q.oscillationCap i j ≤ Real.exp (V+1) := by
  have hExp := Real.exp_le_exp.mpr hUV
  have hNext : Real.exp V ≤ Real.exp (V+1) := Real.exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one)
  have hUpdate (j : ℕ) : P.oscillationCap n j+DK ≤ Real.exp (V+1) := by
    calc
      _ ≤ Real.exp V+Real.exp V := add_le_add ((hP n le_rfl j).2.trans hExp) hDK
      _ = Real.exp V*2 := by ring
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (Real.exp_nonneg _)
  refine ⟨?_,?_,?_⟩
  · rw [hQA,add_max,add_max,add_max]
    exact max_le (hPA.trans hAUV) (max_le hAM (max_le hAK hAP))
  · rw [hQr]
    exact max_le (hPr.trans hExp) (max_le hrK hrP)
  · intro i hi j
    rw [hQM,hQU]
    by_cases hNextIndex : i=n+1
    · subst i
      simp only [Function.update_self,Pi.zero_apply]
      exact ⟨Real.exp_nonneg _,hDP.trans hNext⟩
    · simp only [Function.update_of_ne hNextIndex]
      by_cases hCurrent : i=n
      · subst i
        simp only [Function.update_self]
        exact ⟨hDM.trans hNext,hUpdate j⟩
      · simp only [Function.update_of_ne hCurrent]
        obtain ⟨hm,hu⟩ := hP i (by omega) j
        exact ⟨hm.trans (hExp.trans hNext),hu.trans (hExp.trans hNext)⟩

end ChaplyginBlowup.Acoustic
