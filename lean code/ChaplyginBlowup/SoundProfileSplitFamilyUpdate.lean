import ChaplyginBlowup.SoundProfileActualSplitStageUpdate

/-! The profile used for the coefficient cancellation is exactly the
sum of the updated mean and the updated oscillatory family. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem splitSoundProfileFamily_update_eq (n : ℕ) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile)
    (Mn : SpaceTime → SoundState) (K P : SoundProfile) :
    let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
    let V₀ := Function.update V n (U n)
    let Vnext := Function.update (Function.update V₀ n (fun z => (Mn z.1+U n z)+K z)) (n+1) P
    let Mnext := Function.update (Function.update M n Mn) (n+1) 0
    let Unext := Function.update (Function.update U n (U n+K)) (n+1) P
    Vnext = fun i z => Mnext i z.1+Unext i z := by
  intro V V₀ Vnext Mnext Unext
  have hn : n ≠ n+1 := Nat.ne_of_lt (Nat.lt_succ_self n)
  funext i z
  by_cases hi : i = n+1
  · subst i
    simp only [Vnext,Mnext,Unext,Function.update_self,Pi.zero_apply,zero_add]
  · by_cases hn' : i = n
    · subst i
      simp only [Vnext,Mnext,Unext,Function.update_of_ne hn,Function.update_self,Pi.add_apply,add_assoc]
    · simp only [Vnext,Mnext,Unext,V₀,V,Function.update_of_ne hi,Function.update_of_ne hn']

end ChaplyginBlowup.Acoustic
