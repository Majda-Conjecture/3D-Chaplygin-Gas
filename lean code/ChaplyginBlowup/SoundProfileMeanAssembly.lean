import ChaplyginBlowup.SoundProfileTriangular

/-! Mean and transverse corrections preserve the previously cancelled
coefficient. The fast symbol is evaluated on the actual angular derivative. -/

noncomputable section

open Finset ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 6000000 in
/-- The mean and transverse pieces may be filled after the longitudinal
piece. At the previous order only the fast symbol at the new level matters.
This is the mean-first assembly used in the Chaplygin profile hierarchy,
following the order separation in TorusEuler/HierarchyConcreteMean.lean. -/
theorem soundProfileCoefficient_congr_fastSymbol {N k : ℕ} (hk : 1 ≤ k) (hN : k < N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {w : SpaceTime × ℝ}
    (hφ : DifferentiableAt ℝ φ w.1)
    (hPhase : materialDerivative (fun z => (Z z).fst) φ w.1 = 0)
    {V W : ℕ → SoundProfile} (hOld : ∀ j ≤ k, V j = W j)
    (hNew : soundExchange (spatialGradient φ w.1) (profileAngleDerivative (V (k+1)) w) =
      soundExchange (spatialGradient φ w.1) (profileAngleDerivative (W (k+1)) w)) :
    soundProfileCoefficient N k Z φ V w = soundProfileCoefficient N k Z φ W w := by
  have hPair {m : ℕ} (hm : m ≤ k+1) {ij : ℕ × ℕ}
      (h : ij ∈ profileLevelPairs 1 N m) : ij.1 ≤ k ∧ ij.2 ≤ k := by
    simp only [profileLevelPairs,mem_filter,mem_product,mem_Icc] at h
    omega
  have hSlow : (∑ ij ∈ profileLevelPairs 1 N k,
        soundSpaceOperator (V ij.1 w) (profileSlowJet (V ij.2) w)) =
      ∑ ij ∈ profileLevelPairs 1 N k, soundSpaceOperator (W ij.1 w) (profileSlowJet (W ij.2) w) := by
    apply sum_congr rfl
    intro ij hij
    obtain ⟨h₁,h₂⟩ := hPair (Nat.le_succ k) hij
    rw [hOld _ h₁,hOld _ h₂]
  have hFast : (∑ ij ∈ profileLevelPairs 1 N (k+1),
        soundSpaceOperator (V ij.1 w) (profileFastJet (V ij.2) w (fderiv ℝ φ w.1))) =
      ∑ ij ∈ profileLevelPairs 1 N (k+1),
        soundSpaceOperator (W ij.1 w) (profileFastJet (W ij.2) w (fderiv ℝ φ w.1)) := by
    apply sum_congr rfl
    intro ij hij
    obtain ⟨h₁,h₂⟩ := hPair le_rfl hij
    rw [hOld _ h₁,hOld _ h₂]
  have transportedFast (P : SoundProfile) :
      profileFastJet P w (fderiv ℝ φ w.1) (1,0)+
        soundSpaceOperator (Z w.1) (profileFastJet P w (fderiv ℝ φ w.1)) =
      (-(Z w.1).snd) • soundExchange (spatialGradient φ w.1) (profileAngleDerivative P w) := by
    simpa only [profileFastJet,profileAngleDerivative,Prod.mk.eta] using
      soundFastSymbol_of_material_phase hφ hPhase (Z w.1).snd (profileAngleDerivative P w)
  simp only [soundProfileCoefficient,profileResidualCoefficient_intermediate hk hN]
  rw [hOld k le_rfl,hSlow,hFast,transportedFast (V (k+1)),
    transportedFast (W (k+1)),hNew]

set_option maxHeartbeats 7000000 in
/-- A smooth phase-independent mean and a velocity perpendicular to the
phase normal can be added to the same longitudinal profile. -/
theorem soundProfileCoefficient_add_mean_transverse {N k : ℕ} (hk : 1 ≤ k) (hN : k < N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {w : SpaceTime × ℝ}
    (hφ : DifferentiableAt ℝ φ w.1)
    (hPhase : materialDerivative (fun z => (Z z).fst) φ w.1 = 0)
    (V : ℕ → SoundProfile) (M : SpaceTime → SoundState) (B : SoundProfile)
    (hV : DifferentiableAt ℝ (V (k+1)) w) (hM : DifferentiableAt ℝ M w.1)
    (hB : DifferentiableAt ℝ B w)
    (hTrans : ∀ θ, soundExchange (spatialGradient φ w.1) (B (w.1,θ)) = 0) :
    let W := Function.update V (k+1) (fun z => V (k+1) z+M z.1+B z)
    soundProfileCoefficient N k Z φ W w = soundProfileCoefficient N k Z φ V w := by
  intro W
  let m := spatialGradient φ w.1
  let L : SoundState →L[ℝ] SoundState :=
    ((ContinuousLinearMap.snd ℝ Space ℝ).smulRight m).prod
      ((innerSL ℝ m).comp (ContinuousLinearMap.fst ℝ Space ℝ))
  have hL (Y : SoundState) : L Y = soundExchange m Y := rfl
  have hD (P : SoundProfile) (hP : DifferentiableAt ℝ P w) :
      HasDerivAt (fun θ => P (w.1,θ)) (profileAngleDerivative P w) w.2 := by
    have h := (hP.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right w.1 w.2)).hasDerivAt
    simpa only [Function.comp_def,comp_apply,inr_apply,profileAngleDerivative,Prod.mk.eta] using h
  have hZ : L (profileAngleDerivative B w) = 0 := by
    have hd := L.hasFDerivAt.comp_hasDerivAt w.2 (hD B hB)
    have he : (fun θ => L (B (w.1,θ))) = fun _ : ℝ => (0 : SoundState) :=
      funext fun θ => (hL (B (w.1,θ))).trans (hTrans θ)
    change HasDerivAt (fun θ => L (B (w.1,θ))) (L (profileAngleDerivative B w)) w.2 at hd
    rw [he] at hd
    simpa only [deriv_const] using hd.deriv.symm
  have hWj : W (k+1) = (fun z => V (k+1) z+M z.1+B z) :=
    Function.update_self _ _ _
  have hWd : DifferentiableAt ℝ (W (k+1)) w := by
    rw [hWj]
    exact (hV.add (hM.comp w differentiableAt_fst)).add hB
  have hθ : profileAngleDerivative (W (k+1)) w =
      profileAngleDerivative (V (k+1)) w+profileAngleDerivative B w := by
    have he : HasDerivAt (fun θ => W (k+1) (w.1,θ))
        (profileAngleDerivative (V (k+1)) w+profileAngleDerivative B w) w.2 := by
      rw [hWj]
      exact ((hD _ hV).add_const (M w.1)).add (hD B hB)
    exact (hD (W (k+1)) hWd).unique he
  apply soundProfileCoefficient_congr_fastSymbol hk hN hφ hPhase
    (fun j hj => Function.update_of_ne (show j ≠ k+1 by omega) _ _)
  change L (profileAngleDerivative (W (k+1)) w) = L (profileAngleDerivative (V (k+1)) w)
  rw [hθ,map_add,hZ,add_zero]

end ChaplyginBlowup.Acoustic
