import ChaplyginBlowup.SoundProfileTriangular

/-! Filling the mean and transverse parts of the next profile leaves
the already cancelled coefficient unchanged. -/

noncomputable section

open Finset ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 8500000 in
theorem soundProfileCoefficient_eq_of_prefix_and_exchange
    {N k : ℕ} {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {w : SpaceTime × ℝ} {V W : ℕ → SoundProfile}
    (hφ : DifferentiableAt ℝ φ w.1)
    (hPhase : materialDerivative (fun z => (Z z).fst) φ w.1 = 0)
    (hSame : ∀ j, 1 ≤ j → j ≤ k → V j = W j)
    (hExchange : soundExchange (spatialGradient φ w.1) (profileAngleDerivative (V (k+1)) w) =
      soundExchange (spatialGradient φ w.1) (profileAngleDerivative (W (k+1)) w)) :
    soundProfileCoefficient N k Z φ V w = soundProfileCoefficient N k Z φ W w := by
  let J (U : SoundProfile) := profileFastJet U w (fderiv ℝ φ w.1)
  have hFast (U : SoundProfile) : J U (1,0)+soundSpaceOperator (Z w.1) (J U) =
      (-(Z w.1).snd) • soundExchange (spatialGradient φ w.1) (profileAngleDerivative U w) := by
    simpa only [J,profileFastJet,profileAngleDerivative,Prod.mk.eta] using
      soundFastSymbol_of_material_phase hφ hPhase (Z w.1).snd (profileAngleDerivative U w)
  unfold soundProfileCoefficient profileResidualCoefficient
  apply congrArg₂ (·+·)
  · apply congrArg₂ (·+·)
    · apply congrArg₂ (·+·)
      · apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨hm,hjk⟩ := mem_filter.mp hj
        dsimp only
        rw [hSame j (mem_Icc.mp hm).1 hjk.le]
      · apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨hm,hjk⟩ := mem_filter.mp hj
        have h₁ := (mem_Icc.mp hm).1
        have he : j = k+1 := by omega
        subst j
        change J (V (k+1)) (1,0)+soundSpaceOperator (Z w.1) (J (V (k+1))) =
          J (W (k+1)) (1,0)+soundSpaceOperator (Z w.1) (J (W (k+1)))
        rw [hFast (V (k+1)),hFast (W (k+1)),hExchange]
    · apply Finset.sum_congr rfl
      intro ij hij
      simp only [profileLevelPairs,mem_filter,mem_product,mem_Icc] at hij
      dsimp only
      rw [hSame ij.1 hij.1.1.1 (by omega),hSame ij.2 hij.1.2.1 (by omega)]
  · apply Finset.sum_congr rfl
    intro ij hij
    simp only [profileLevelPairs,mem_filter,mem_product,mem_Icc] at hij
    dsimp only
    rw [hSame ij.1 hij.1.1.1 (by omega),hSame ij.2 hij.1.2.1 (by omega)]

/-- The literal next-level update by a mean and a transverse profile is
invisible to the fast symbol at this coefficient. -/
theorem soundProfileCoefficient_eq_after_mean_transverse_update
    {N k : ℕ} {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {x : SpaceTime} {θ : ℝ} {V W : ℕ → SoundProfile}
    (hφ : DifferentiableAt ℝ φ x)
    (hPhase : materialDerivative (fun z => (Z z).fst) φ x = 0)
    (hSame : ∀ j, 1 ≤ j → j ≤ k → V j = W j)
    (hV : DifferentiableAt ℝ (V (k+1)) (x,θ)) (hW : DifferentiableAt ℝ (W (k+1)) (x,θ))
    (mean : SoundState) (K : ℝ → SoundState)
    (hK : ∀ s, soundExchange (spatialGradient φ x) (K s) = 0)
    (hUpdate : ∀ s, W (k+1) (x,s) = V (k+1) (x,s)+mean+K s) :
    soundProfileCoefficient N k Z φ V (x,θ) = soundProfileCoefficient N k Z φ W (x,θ) := by
  apply soundProfileCoefficient_eq_of_prefix_and_exchange hφ hPhase hSame
  let m := spatialGradient φ x
  let X : SoundState →L[ℝ] SoundState :=
    ((toSpanSingleton ℝ m).comp (snd ℝ Space ℝ)).prod ((innerSL ℝ m).comp (fst ℝ Space ℝ))
  have hEq : (fun s => X (W (k+1) (x,s))) = fun s => X (V (k+1) (x,s))+X mean := by
    funext s
    rw [hUpdate s,map_add,map_add,show X (K s) = 0 from hK s,add_zero]
  have hV' : HasDerivAt (fun s => V (k+1) (x,s)) (profileAngleDerivative (V (k+1)) (x,θ)) θ :=
    (hV.hasFDerivAt.comp θ (hasFDerivAt_prodMk_right x θ)).hasDerivAt
  have hW' : HasDerivAt (fun s => W (k+1) (x,s)) (profileAngleDerivative (W (k+1)) (x,θ)) θ :=
    (hW.hasFDerivAt.comp θ (hasFDerivAt_prodMk_right x θ)).hasDerivAt
  have hVL := (X.hasFDerivAt.comp_hasDerivAt θ hV').add_const (X mean)
  have hWL := X.hasFDerivAt.comp_hasDerivAt θ hW'
  change HasDerivAt (fun s => X (W (k+1) (x,s))) _ θ at hWL
  rw [hEq] at hWL
  exact hVL.unique hWL

end ChaplyginBlowup.Acoustic
