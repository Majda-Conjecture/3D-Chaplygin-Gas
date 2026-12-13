import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.ManuscriptCorrectedVelocityTimeAgreement
import ChaplyginBlowup.ClosedSobolevJacobiCurvatureBound

/-! The exact velocity's first two time layers and the time rate of its
spatial Jacobian agree with the actual closed-slab derivatives. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray

set_option maxHeartbeats 10000000 in
theorem closedSlab_velocityTimeAndSpaceRates {T : ℝ} (hT : 0 < T)
    {v : SpaceTime → Space} (hv : ContDiff ℝ 2 v)
    (hV : ContDiffOn ℝ ∞ v (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let v₁ := directional (1,0) v
    let v₂ := directional (1,0) v₁
    let J := velocityJacobian v
    ContDiffOn ℝ ∞ v₁ S ∧ ContDiffOn ℝ ∞ v₂ S ∧ ContDiffOn ℝ ∞ J S ∧
      EqOn (directional (1,0) J) (velocityJacobian v₁) S := by
  intro S v₁ v₂ J
  let I := Icc (0:ℝ) T
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  have hRate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : SpaceTime → E} (h : ContDiff ℝ 1 f) :
      EqOn (directional (1,0) f) (fun z => iteratedDerivWithin 1 (fun s => f (s,z.2)) I z.1) S := by
    intro z hz
    have hD := (hasDerivAt_timeSlice (z := z) (h.differentiable one_ne_zero z)).hasDerivWithinAt (s := I)
    simpa only [iteratedDerivWithin_succ',iteratedDerivWithin_zero] using (hD.derivWithin (hI z.1 hz.1)).symm
  have hv₁ : ContDiff ℝ 1 v₁ := contDiffOn_univ.mp
    ((hv.contDiffOn.fderiv_of_isOpen isOpen_univ (m := 1) (by norm_num)).clm_apply contDiffOn_const)
  have hvFirst : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hV₁ : ContDiffOn ℝ ∞ v₁ S :=
    (profile_timeJet_contDiffOn_closedSlab hT isOpen_univ hV 1).congr (hRate hvFirst)
  have hV₂ : ContDiffOn ℝ ∞ v₂ S :=
    (profile_timeJet_contDiffOn_closedSlab hT isOpen_univ hV₁ 1).congr (hRate hv₁)
  have hJ : ContDiff ℝ 1 J := contDiffOn_univ.mp
    (velocityJacobian_contDiffOn_one_of_two isOpen_univ hv.contDiffOn)
  obtain ⟨hJs,hComm⟩ := profile_timeJet_spatialSliceDerivative hT isOpen_univ hV 1
  refine ⟨hV₁,hV₂,hJs,?_⟩
  intro z hz
  refine (hRate hJ hz).trans ((hComm hz).trans ?_)
  have hEq : (fun x : Space => iteratedDerivWithin 1 (fun s => v (s,x)) I z.1) = fun x => v₁ (z.1,x) := by
    funext x
    exact (hRate hvFirst (show (z.1,x) ∈ S from ⟨hz.1,mem_univ x⟩)).symm
  change fderiv ℝ (fun x : Space => iteratedDerivWithin 1 (fun s => v (s,x)) I z.1) z.2 =
    fderiv ℝ (fun x => v₁ (z.1,x)) z.2
  rw [hEq]

end ChaplyginBlowup.Acoustic
