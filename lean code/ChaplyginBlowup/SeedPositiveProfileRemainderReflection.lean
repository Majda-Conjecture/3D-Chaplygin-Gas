import ChaplyginBlowup.SoundProfileReflection

/-! The physical source only reads positive profile indices. Its reflection
therefore follows from the actual finite prefix without a value at index zero. -/
noncomputable section
open Set InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

theorem profileKnownForce_zero_index (n : ℕ) (m : Space) (V : ℕ → SoundProfile) (w : SpaceTime × ℝ) :
    profileKnownForce n m (Function.update V 0 0) w = profileKnownForce n m V w := by
  unfold profileKnownForce
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ stages
    simp only [profileLevelPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at stages
    rw [Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : j ≠ 0)]

theorem soundProfileRemainder_reflect_positive {O : Set SpaceTime} (hO : IsOpen O)
    (maps : MapsTo soundSpaceReflect O O) {n : ℕ} (hn : 2 ≤ n)
    {Z : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile} {W U : SoundProfile}
    (sZ : DifferentiableOn ℝ Z O)
    (sV : ∀ j, 1 ≤ j → j < n → DifferentiableOn ℝ (V j) (O ×ˢ (univ : Set ℝ)))
    (sW : DifferentiableOn ℝ W (O ×ˢ (univ : Set ℝ)))
    (zsym : ∀ z ∈ O, Z (soundSpaceReflect z) = soundStateReflect (Z z))
    (msym : ∀ z ∈ O, m (soundSpaceReflect z) = m z)
    (vsym : ∀ j, 1 ≤ j → j < n → ∀ e ∈ O ×ˢ (univ : Set ℝ),
      V j (soundProfileInputReflect e) = soundStateReflect (V j e))
    (wsym : ∀ e ∈ O ×ˢ (univ : Set ℝ), W (soundProfileInputReflect e) = soundStateReflect (W e))
    (usym : ∀ e ∈ O ×ˢ (univ : Set ℝ), U (soundProfileInputReflect e) = soundStateReflect (U e)) :
    let F (e : SpaceTime × ℝ) := profileLinearized Z W e+profileKnownForce n (m e.1) V e+
      (⟪m e.1,(U e).fst⟫_ℝ • (profileAngleDerivative (V 1) e).fst,0)
    ∀ e ∈ O ×ˢ (univ : Set ℝ), F (soundProfileInputReflect e) = soundStateReflect (F e) := by
  let V' := Function.update V 0 0
  have sv' (j : ℕ) (hj : j < n) : DifferentiableOn ℝ (V' j) (O ×ˢ (univ : Set ℝ)) := by
    by_cases z : j = 0
    · subst j
      simp only [V',Function.update_self]
      exact differentiableOn_zero
    · simpa only [V',Function.update_of_ne z] using sV j (by omega) hj
  have pv' (j : ℕ) (hj : j < n) (e : SpaceTime × ℝ) (he : e ∈ O ×ˢ univ) :
      V' j (soundProfileInputReflect e) = soundStateReflect (V' j e) := by
    by_cases z : j = 0
    · subst j
      simp only [V',Function.update_self,Pi.zero_apply,map_zero]
    · simpa only [V',Function.update_of_ne z] using vsym j (by omega) hj e he
  intro F e he
  have eq := soundProfileRemainder_reflect hO maps hn (V := V') sZ sv' sW zsym msym pv' wsym usym e he
  simpa only [F,V',profileKnownForce_zero_index,Function.update_of_ne (by decide : 1 ≠ 0)] using eq

end ChaplyginBlowup.Acoustic
