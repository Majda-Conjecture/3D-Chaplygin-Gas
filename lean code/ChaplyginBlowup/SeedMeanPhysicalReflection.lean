import ChaplyginBlowup.SeedMeanPhysicalCone

/-! The originally chosen zero-Cauchy mean has the reflection of its
source. Uniqueness follows from the same local energy cone argument. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 7200000 in
theorem seedMean_eqOn_of_sameCauchyProblem {T speed K : ℝ}
    (hT : 0 < T) (hs : 0 ≤ speed) (hK : 0 ≤ K)
    {W L M F : SpaceTime → SoundState} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ M S →
    EqOn (soundJetLinearizationWithin S W L) F S →
    EqOn (soundJetLinearizationWithin S W M) F S → (∀ x, L (0,x) = M (0,x)) →
    (∀ z ∈ O, ‖(W z).fst‖+|(W z).snd| ≤ speed) →
    (∀ z ∈ O, ∀ i : Fin 3, ‖fderiv ℝ (soundFibreEquiv ∘ W) z (0,axis i)‖ ≤ K) →
    EqOn L M S := by
  intro I S O hW hL hM hFL hFM hInit hSpeed hGrad
  let U := L-M
  let R := -(speed*T)-1
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hEq : EqOn (soundJetLinearizationWithin S W U) 0 S := by
    intro z hz
    have hD : fderivWithin ℝ U S z = fderivWithin ℝ L S z-fderivWithin ℝ M S z :=
      fderivWithin_sub (hS z hz) (hL.differentiableOn (by simp) z hz) (hM.differentiableOn (by simp) z hz)
    have hL₁ := hFL hz
    have hM₁ := hFM hz
    change soundJetLinearizationWithin S W L z = F z at hL₁
    change soundJetLinearizationWithin S W M z = F z at hM₁
    have hDiff : soundJetLinearizationWithin S W U z =
        soundJetLinearizationWithin S W L z-soundJetLinearizationWithin S W M z := by
      simp only [soundJetLinearizationWithin,soundJetResidual,hD,U,Pi.sub_apply,sub_apply,map_sub,LinearMap.sub_apply]
      abel
    rw [hDiff,hL₁,hM₁,sub_self]
    rfl
  have hCone := seedMean_tsupport_in_sourceCone (R := R) (W := W) (L := U)
    hT hs hK hW (hL.sub hM) hEq (fun x => sub_eq_zero.mpr (hInit x))
    hSpeed hGrad (fun _ _ _ _ => rfl)
  rintro ⟨t,x⟩ hz
  by_contra hne
  have hx := hCone t hz.1 (subset_tsupport _ (sub_ne_zero.mpr hne))
  have hBound : ‖x‖ ≤ R+speed*t := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  dsimp only [R] at hBound
  linarith only [hBound,norm_nonneg x,mul_le_mul_of_nonneg_left hz.1.2 hs]

set_option maxHeartbeats 7700000 in
theorem seedMean_reflect_of_reflectedSource {T speed K : ℝ}
    (hT : 0 < T) (hs : 0 ≤ speed) (hK : 0 ≤ K)
    {W L F : SpaceTime → SoundState} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ L S →
    EqOn (reflectSoundCorrection W) W S → EqOn (reflectSoundCorrection F) F S →
    EqOn (soundJetLinearizationWithin S W L) F S → (∀ x, L (0,x) = 0) →
    (∀ z ∈ O, ‖(W z).fst‖+|(W z).snd| ≤ speed) →
    (∀ z ∈ O, ∀ i : Fin 3, ‖fderiv ℝ (soundFibreEquiv ∘ W) z (0,axis i)‖ ≤ K) →
    EqOn (reflectSoundCorrection L) L S := by
  intro I S O hW hL hWsym hFsym hLL hInit hSpeed hGrad
  let M := reflectSoundCorrection L
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hR : MapsTo soundSpaceReflect S S := fun _ hz => ⟨hz.1,mem_univ _⟩
  have hM : ContDiffOn ℝ ∞ M S := soundStateReflect.contDiff.comp_contDiffOn
    (hL.comp soundSpaceReflect.contDiff.contDiffOn hR)
  have hMW : EqOn (soundJetLinearizationWithin S W M) F S := by
    intro z hz
    have hWjet := fderivWithin_reflectSoundCorrection hS hR (hW.differentiableOn (by simp)) hz
    have hLjet : fderivWithin ℝ M S z = _ :=
      fderivWithin_reflectSoundCorrection hS hR (hL.differentiableOn (by simp)) hz
    have hD : fderivWithin ℝ W S z = soundJetReflect (fderivWithin ℝ W S (soundSpaceReflect z)) :=
      (fderivWithin_congr' hWsym hz).symm.trans hWjet
    have hCov : soundJetLinearizationWithin S W M z =
        soundStateReflect (soundJetLinearizationWithin S W L (soundSpaceReflect z)) := by
      unfold soundJetLinearizationWithin
      rw [hD,hLjet,← hWsym hz,map_add]
      exact congrArg₂ (·+·) (soundJetResidual_reflect _ _) (soundSpaceOperator_reflect _ _)
    rw [hCov,hLL (hR hz)]
    exact hFsym hz
  have h₀ (x : Space) : M (0,x) = L (0,x) := by
    change soundStateReflect (L (0,-x)) = L (0,x)
    rw [hInit,hInit,map_zero]
  exact seedMean_eqOn_of_sameCauchyProblem hT hs hK hW hM hL hMW hLL h₀ hSpeed hGrad

end ChaplyginBlowup.Seed
