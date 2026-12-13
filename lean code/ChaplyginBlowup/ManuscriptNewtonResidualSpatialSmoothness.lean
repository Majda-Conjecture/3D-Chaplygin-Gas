import ChaplyginBlowup.ClosedSobolevSpaceTimeRegularity
import ChaplyginBlowup.ClosedSobolevJacobiCurvatureBound
import ChaplyginBlowup.SoundBackgroundOffShellResidual

/-! The actual first time trace supplies the spatial regularity of
the original momentum residual on every closed time slice. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem soundMomentumResidual_spatialSmooth_of_timeTrace {T : ℝ}
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v)
    (hcS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hvS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (V : List Space → Trace T EnergySpace)
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t))
    (hRep : ∀ (t : Icc (0:ℝ) T), (V [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => fderiv ℝ (soundPerturbation v c) (t,x) (1,0)) :
    ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => (soundResidual v c (t,x)).1) := by
  let F := soundPerturbation v c
  let S := WithLp.sndL 2 ℝ ℝ Space
  have hF : ContDiff ℝ 1 F := energyPairMap.contDiff.comp ((hc.sub contDiff_const).prodMk hv)
  have hFc : Continuous (directional (1,0) F) := (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB,hSmooth⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives V hV
  intro t
  let U (x : Space) := directional (1,0) F (t,x)
  have hAE : U =ᵐ[(volume : Measure Space)] (B [] t : Space → AcousticFibre) :=
    (hRep t).symm.trans (hB [] t)
  have hU : U = (B [] t : Space → AcousticFibre) :=
    Measure.eq_of_ae_eq hAE (hFc.comp (continuous_const.prodMk continuous_id)) (B [] t).continuous
  have hvT : (fun x => directional (1,0) v (t,x)) = S ∘ U := by
    funext x
    exact directional_map S (1,0) (hF.differentiable (by simp) (t,x))
  have hVt : ContDiff ℝ ∞ (fun x => directional (1,0) v (t,x)) := by
    rw [hvT,hU]
    exact S.contDiff.comp (hSmooth [] t)
  have hAdv : ContDiff ℝ ∞ (fun x => fderiv ℝ (fun y => v (t,y)) x (v (t,x))) :=
    ((hvS t).fderiv_right (m := ∞) (by simp)).clm_apply (hvS t)
  have hGrad : ContDiff ℝ ∞ (fun x => spatialGradient c (t,x)) := by
    rw [show (fun x => spatialGradient c (t,x)) = gradient (fun x => c (t,x)) from
      funext fun x => spatialGradient_slice (hc.differentiable (by simp) (t,x))]
    exact smooth_gradient (hcS t)
  have hEq : (fun x => (soundResidual v c (t,x)).1) =
      fun x => directional (1,0) v (t,x)+fderiv ℝ (fun y => v (t,y)) x (v (t,x))-
        c (t,x) • spatialGradient c (t,x) := by
    funext x
    unfold soundResidual
    rw [materialDerivative_eq_time_add_spatial_of_differentiableAt (hv.differentiable (by simp) (t,x))]
  rw [hEq]
  exact (hVt.add hAdv).sub ((hcS t).smul hGrad)

end ChaplyginBlowup.Acoustic
