import ChaplyginBlowup.SoundSlabLinearizedTime
import ChaplyginBlowup.SoundClassicalJets

/-! The homogeneous recurrence of the manuscript for the positive
time derivatives of the same closed-slab symmetric state. -/

noncomputable section

open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

def soundSlabTimeJet (S : Set SpaceTime) (Z : SpaceTime → AcousticFibre) (n : ℕ) :=
  orderedDerivativeWithin S (List.replicate n ((1,0):SpaceTime)) Z

theorem soundSlabTimeJet_zero (S : Set SpaceTime) (Z : SpaceTime → AcousticFibre) :
    soundSlabTimeJet S Z 0 = Z := rfl

private theorem soundSlabTimeJet_first_iterate (S : Set SpaceTime) (Z : SpaceTime → AcousticFibre)
    (k : ℕ) : soundSlabTimeJet S (soundSlabTimeJet S Z 1) k = soundSlabTimeJet S Z (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [soundSlabTimeJet,List.replicate_succ,orderedDerivativeWithin] at ih ⊢
    change (fun z => fderivWithin ℝ (soundSlabTimeJet S (soundSlabTimeJet S Z 1) k) S z (1,0)) =
      (fun z => fderivWithin ℝ (soundSlabTimeJet S Z (k+1)) S z (1,0))
    rw [show soundSlabTimeJet S (soundSlabTimeJet S Z 1) k = soundSlabTimeJet S Z (k+1) from ih]

theorem soundSlabTimeJet_smoothOn {T : ℝ} (hT : 0 < T)
    {Z : SpaceTime → AcousticFibre} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ Z S → ∀ n, ContDiffOn ℝ ∞ (soundSlabTimeJet S Z n) S :=
  fun hZ n => orderedDerivativeWithin_contDiffOn ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hZ _

theorem soundSlabTimeJet_slice_smooth {T : ℝ} (hT : 0 < T)
    {Z : SpaceTime → AcousticFibre} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ Z S → ∀ n (t : I),
      ContDiff ℝ ∞ (fun x => soundSlabTimeJet S Z n (t,x)) := by
  intro I S hZ n t
  apply contDiffOn_univ.mp
  exact (soundSlabTimeJet_smoothOn hT hZ n).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨t.property,mem_univ x⟩)

set_option maxHeartbeats 7500000 in
theorem soundSlabTimeJet_recurrence {T : ℝ} (hT : 0 < T) (n : ℕ)
    {Z : SpaceTime → AcousticFibre} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ Z S →
    EqOn (fun z => fderivWithin ℝ Z S z (1,0))
      (fun z => ∑ i : Fin 3, soundPrincipal (axis i) (Z z)
        (fderivWithin ℝ Z S z (0,axis i))) S →
    ∀ (t : I),
      let J (k : ℕ) (x : Space) := soundSlabTimeJet S Z k (t,x)
      J (n+2) = fun x => ∑ i : Fin 3, ∑ j ∈ range (n+1), n.choose j •
        (soundPrincipal (axis i) (J j x) (directional (axis i) (J (n-j+1)) x) +
         soundPrincipal (axis i) (J (n-j+1) x) (directional (axis i) (J j) x)) := by
  intro I S hZ hEq t J
  let U := soundSlabTimeJet S Z 1
  obtain ⟨hU,hLin⟩ := soundSlab_time_derivative_linearized hT hZ hEq
  have hLin' : EqOn (fun z => fderivWithin ℝ U S z (1,0)) (fun z =>
      (0:AcousticFibre) + ∑ i : Fin 3,
        (soundPrincipal (axis i) (Z z) (fderivWithin ℝ U S z (0,axis i)) +
         soundPrincipal (axis i) (U z) (fderivWithin ℝ Z S z (0,axis i)))) S := by
    intro z hz
    simpa only [zero_add,U,S,I,soundSlabTimeJet,List.replicate_succ,List.replicate_zero,
      orderedDerivativeWithin] using hLin hz
  have hRec := soundSlab_forced_timeLeibniz hT n hZ hU contDiffOn_const hLin'
  have hZero (k : ℕ) : soundSlabTimeJet S (fun _ => (0:AcousticFibre)) k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (fun z => fderivWithin ℝ (soundSlabTimeJet S (fun _ => (0:AcousticFibre)) k) S z (1,0)) = 0
      rw [ih]
      funext z
      simp only [fderivWithin_zero,ContinuousLinearMap.zero_apply,Pi.zero_apply]
  funext x
  have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ x⟩
  have h := hRec hz
  have hDir (k : ℕ) (i : Fin 3) :
      fderivWithin ℝ (soundSlabTimeJet S Z k) S (t,x) (0,axis i) = directional (axis i) (J k) x :=
    classicalSoundJet_eq_slice (uniqueDiffOn_Icc hT) (soundSlabTimeJet_smoothOn hT hZ k) t.property x [i]
  change soundSlabTimeJet S U (n+1) (t,x) = soundSlabTimeJet S (fun _ => 0) n (t,x) +
    ∑ i : Fin 3, ∑ j ∈ range (n+1), n.choose j •
      (soundPrincipal (axis i) (soundSlabTimeJet S Z j (t,x))
        (fderivWithin ℝ (soundSlabTimeJet S U (n-j)) S (t,x) (0,axis i)) +
       soundPrincipal (axis i) (soundSlabTimeJet S U (n-j) (t,x))
        (fderivWithin ℝ (soundSlabTimeJet S Z j) S (t,x) (0,axis i))) at h
  simp only [U,soundSlabTimeJet_first_iterate,hZero,Pi.zero_apply,zero_add,hDir] at h
  exact h

end ChaplyginBlowup.Acoustic
