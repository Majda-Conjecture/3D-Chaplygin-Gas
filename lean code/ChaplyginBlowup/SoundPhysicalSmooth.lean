import ChaplyginBlowup.SoundJointDerivative
import ChaplyginBlowup.SoundPhysicalRHSUniform

/-! All the spatial jets have their own time derivatives given by finite
products of the same family. Induction gives joint smoothness up to time zero. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped Topology ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 12000000 in
theorem soundPhysical_jet_smoothOn {T : ℝ} (hT : 0 ≤ T) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∀ (Z : List (Fin 3) → C(I,Cᵇ)),
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i :: l) t x)) x) →
      (∀ l, ∃ D : I → Cᵇ,
        (∀ t x, D t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
        ∀ t : I, HasDerivWithinAt (fun s => Z l (projIcc 0 T hT s)) (D t) I t) →
      ∀ l, ContDiffOn ℝ ∞ (fun z : SpaceTime => Z l (projIcc 0 T hT z.1) z.2) S := by
  intro I S Z hSpace hTime
  choose D hD hDer using hTime
  let F (l : List (Fin 3)) (z : SpaceTime) := Z l (projIcc 0 T hT z.1) z.2
  let P (l : List (Fin 3)) (z : SpaceTime) := soundPhysicalRHS l (fun j => F j z)
  let A (l : List (Fin 3)) (z : SpaceTime) : SpaceTime →L[ℝ] AcousticFibre :=
    (fst ℝ ℝ Space).smulRight (P l z) +
      (soundSpatialDifferential (fun i => F (i :: l) z)).comp (snd ℝ ℝ Space)
  have hA (l : List (Fin 3)) (z : SpaceTime) (hz : z ∈ S) :
      HasFDerivWithinAt (F l) (A l z) S z := by
    let t : I := ⟨z.1,hz.1⟩
    have ht : projIcc 0 T hT z.1 = t := projIcc_of_mem hT hz.1
    have hX : HasFDerivAt (Z l (projIcc 0 T hT z.1) : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => F (i :: l) z)) z.2 := by
      simpa only [F,ht] using hSpace l t z.2
    have h := ChaplyginBlowup.hasFDerivWithinAt_eval_time_space (hDer l t) hX
    change HasFDerivWithinAt (F l)
      ((fst ℝ ℝ Space).smulRight (D l t z.2)+
        (soundSpatialDifferential (fun i => F (i :: l) z)).comp (snd ℝ ℝ Space)) S z at h
    have he : D l t z.2 = P l z := by simpa only [P,F,ht] using hD l t z.2
    exact h.congr_fderiv (by dsimp only [A]; rw [he])
  have hC (l : List (Fin 3)) : ContinuousOn (F l) S :=
    ((((Z l).continuous.comp continuous_projIcc).comp continuous_fst).eval
      continuous_snd).continuousOn
  exact fun l => soundPhysical_contDiffOn_of_joint_derivatives F hC hA l

end ChaplyginBlowup.Acoustic
