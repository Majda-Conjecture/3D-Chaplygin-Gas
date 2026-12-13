import ChaplyginBlowup.SeedClosedStepPhysicalReflection
import ChaplyginBlowup.SeedProfileMeanSourceReflection
import ChaplyginBlowup.SeedMeanPhysicalReflection
import ChaplyginBlowup.SeedFiniteProfileFamilyOnPreparedSlab

/-! Propagate physical reflection through an existing finite seed history.
At a completed index the mean and transverse correction are selected by
their original zero-data problems. No parity of a higher layer is assumed. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray

variable {T p : ℝ} {Z : SpaceTime → SoundState} {m : SpaceTime → Space}
    {initial V : ℕ → SoundProfile} {N : ℕ}

private theorem order_from_pair (h : FiniteProfileConstruction T p Z m initial N V) : 2 ≤ N := by
  induction h <;> omega

private theorem incoming_regularity (h : FiniteProfileConstruction T p Z m initial N V)
    (hT : 0 < T) (hp : 0 < p) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let reg (g : SoundProfile) := ContDiffOn ℝ ∞ g Ω ∧ ∀ z ∈ S, Function.Periodic (fun θ => g (z,θ)) p
    ContDiffOn ℝ ∞ (fun z => (Z z).snd) S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, (Z z).snd ≠ 0) → (∀ z ∈ S, m z ≠ 0) → reg (initial 2) → reg (V N) := by
  intro S Ω reg sC sm c0 m0 base
  cases h with
  | initialPair => exact base
  | @next n A prev F L κ P J J' hJ hJ' sF sL l0 rawMean mean offL k0 step =>
    simp only [Function.update_self]
    obtain ⟨_,_,Rt,Rl,_,sRl,_,_,_,per,_,off,_,prim⟩ := step
    obtain ⟨smooth,periodic,_⟩ := closedLongitudinalProfile_properties hT hp sC sm c0 m0 sRl per off
    refine ⟨smooth.congr (fun e he => prim e he),?_⟩
    intro z hz θ
    change P (z,θ+p) = P (z,θ)
    rw [prim (z,θ+p) ⟨hz,mem_univ _⟩,prim (z,θ) ⟨hz,mem_univ _⟩]
    exact (periodic z hz).1 θ

theorem FiniteProfileConstruction.reflection_of_initial_pair
    (history : FiniteProfileConstruction T p Z m initial N V) (hT : 0 < T) (hp : 0 < p)
    {speed K : ℝ} (hs : 0 ≤ speed) (hK : 0 ≤ K) (X : SpaceTime → Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let B (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) (m z)
    let parity (g : SoundProfile) := ∀ e ∈ Ω, g (soundProfileInputReflect e) = soundStateReflect (g e)
    let reg (g : SoundProfile) := ContDiffOn ℝ ∞ g Ω ∧ ∀ z ∈ S, Function.Periodic (fun θ => g (z,θ)) p
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ m S → (∀ z ∈ S, (Z z).snd ≠ 0) → (∀ z ∈ S, m z ≠ 0) →
    (∀ z ∈ S, Z (soundSpaceReflect z) = soundStateReflect (Z z)) → (∀ z ∈ S, m (soundSpaceReflect z) = m z) →
    ContDiffOn ℝ 1 X S → (∀ t ∈ I, ∀ x, ∃ y, X (t,y) = x) →
    (∀ t ∈ I, ∀ y, HasDerivWithinAt (fun s => X (s,y)) (v (t,X (t,y))) I t) →
    ContinuousOn B S → (∀ z ∈ S, B (soundSpaceReflect z) = B z) →
    (∀ z ∈ O, ‖(Z z).fst‖+|(Z z).snd| ≤ speed) →
    (∀ z ∈ O, ∀ i : Fin 3, ‖fderiv ℝ (soundFibreEquiv ∘ Z) z (0,axis i)‖ ≤ K) →
    (∀ j ∈ Finset.Icc 1 2, reg (initial j) ∧ parity (initial j)) →
    (∀ j ∈ Finset.Icc 1 N, reg (V j)) → ∀ j ∈ Finset.Icc 1 N, parity (V j) := by
  intro I S O Ω v B parity reg sZ sm c0 m0 pZ pm sX onto flow sB pB cap grad start
  have inv (u : SoundState) : soundStateReflect (soundStateReflect u) = u := by
    simp only [soundStateReflect_apply,neg_neg,Prod.mk.eta]
  have zFixed : EqOn (reflectSoundCorrection Z) Z S := by
    intro z hz
    change soundStateReflect (Z (soundSpaceReflect z)) = Z z
    rw [pZ z hz,inv]
  induction history with
  | initialPair => exact fun _ j hj => (start j hj).2
  | @next n A prev F L κ P J J' hJ hJ' sF sL l0 rawMean mean offL k0 step ih =>
    intro finalReg
    have hn : 2 ≤ n := order_from_pair prev
    have oldReg (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : reg (A j) := by
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
      rcases hi.lt_or_eq with lt | rfl
      · have reg' := finalReg j (Finset.mem_Icc.mpr ⟨lo,by omega⟩)
        simpa only [Function.update_of_ne (by omega : j ≠ n+1),Function.update_of_ne lt.ne] using reg'
      · exact incoming_regularity prev hT hp sZ.snd sm c0 m0 (start 2 (by decide)).1
    have oldParity := ih oldReg
    have src := seedProfileMeanSource_reflect_on_closedSlab hT hn sm sF pm
      (fun j hj => ⟨(oldReg j hj).1,(oldReg j hj).2,oldParity j hj⟩) rawMean
    have fixed := seedMean_reflect_of_reflectedSource hT hs hK sZ sL zFixed src mean l0 cap grad
    have meanParity (z : SpaceTime) (hz : z ∈ S) : L (soundSpaceReflect z) = soundStateReflect (L z) := by
      have h := fixed hz
      change soundStateReflect (L (soundSpaceReflect z)) = L z at h
      exact (inv (L (soundSpaceReflect z))).symm.trans (congrArg soundStateReflect h)
    have pair := ClosedProfileStepEquations.reflection_from_actual_mean hT hp hn (X := X) step
      sZ sL sm pZ meanParity pm m0 sX onto flow sB pB (fun j hj => ⟨(oldReg j hj).1,oldParity j hj⟩) k0
    intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    by_cases next : j = n+1
    · subst j
      simpa only [Function.update_self] using pair.2
    rw [Function.update_of_ne next]
    by_cases current : j = n
    · subst j
      simpa only [Function.update_self] using pair.1
    rw [Function.update_of_ne current]
    exact oldParity j (Finset.mem_Icc.mpr ⟨lo,by omega⟩)

end ChaplyginBlowup.Seed
