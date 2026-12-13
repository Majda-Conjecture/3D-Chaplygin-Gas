import ChaplyginBlowup.SoundConservativeRateCancellation

/-! On a smooth spatial slice, expand the actual conservative rate into
the manuscript's two first-order products and the fixed weight term. -/

noncomputable section

open ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 14000000 in
theorem soundConservativeSpatialRate_eq_symmetric {x : Space}
    {Z U : Space → AcousticFibre} (hZ : DifferentiableAt ℝ Z x) (hU : DifferentiableAt ℝ U x)
    (F : AcousticFibre) (g : Space) :
    let P (i : Fin 3) := soundPrincipal (axis i)
    let C := weightedSoundConservativeLower g (Z x)
      (fderiv ℝ (fun y => (Z y).fst) x) (fderiv ℝ (fun y => (Z y).snd) x)
    F+C (U x)+∑ i : Fin 3, fderiv ℝ (fun y => P i (Z y) (U y)) x (axis i) =
      F+(∑ i : Fin 3, P i (Z x) (fderiv ℝ U x (axis i)))+
        linearSoundLowerFromSpatialDerivative (fderiv ℝ Z x) (U x)-
        ∑ i : Fin 3, g i • P i (Z x) (U x) := by
  intro P C
  let D := fderiv ℝ Z x
  have hC₁ : fderiv ℝ (fun y => (Z y).fst) x = (WithLp.fstL 2 ℝ ℝ Space).comp D :=
    ((WithLp.fstL 2 ℝ ℝ Space).hasFDerivAt.comp x hZ.hasFDerivAt).fderiv
  have hC₂ : fderiv ℝ (fun y => (Z y).snd) x = (WithLp.sndL 2 ℝ ℝ Space).comp D :=
    ((WithLp.sndL 2 ℝ ℝ Space).hasFDerivAt.comp x hZ.hasFDerivAt).fderiv
  have hCancel : C (U x)+(∑ i : Fin 3, P i (D (axis i)) (U x)) =
      linearSoundLowerFromSpatialDerivative D (U x)-∑ i : Fin 3, g i • P i (Z x) (U x) := by
    dsimp only [C]
    rw [hC₁,hC₂]
    exact weightedSoundConservativeLower_add_fluxDerivative_eq g (Z x) (U x) D
  have hFlux (i : Fin 3) :
      fderiv ℝ (fun y => P i (Z y) (U y)) x (axis i) =
        P i (Z x) (fderiv ℝ U x (axis i))+P i (D (axis i)) (U x) := by
    have hP : HasFDerivAt (fun y => P i (Z y)) ((P i).comp D) x :=
      (P i).hasFDerivAt.comp x hZ.hasFDerivAt
    rw [(hP.clm_apply hU.hasFDerivAt).fderiv]
    simp only [add_apply,comp_apply,flip_apply]
  simp only [hFlux,Finset.sum_add_distrib]
  calc
    _ = F+(∑ i : Fin 3, P i (Z x) (fderiv ℝ U x (axis i)))+
        (C (U x)+∑ i : Fin 3, P i (D (axis i)) (U x)) := by abel
    _ = _ := by rw [hCancel]; abel

end ChaplyginBlowup.Acoustic
