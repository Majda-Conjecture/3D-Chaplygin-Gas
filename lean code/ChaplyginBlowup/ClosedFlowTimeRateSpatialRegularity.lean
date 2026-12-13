import ChaplyginBlowup.AcousticLinearConjugation
import ChaplyginBlowup.LagrangianPiolaTransport

/-! The physical time-rate formulas have smooth spatial slices on both
closed faces as well as in the open time interval. -/

noncomputable section

open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem closedFlow_inversePositionRates_spatial_contDiff {t : ℝ} {Y v : SpaceTime → Space}
    (hY : ContDiff ℝ ∞ (fun x => Y (t,x))) (hv : ContDiff ℝ ∞ (fun x => v (t,x)))
    (hvt : ContDiff ℝ ∞ (fun x => directional (1,0) v (t,x))) :
    let Q := velocityJacobian Y
    let g (z : SpaceTime) := -(Q z (v z))
    let h (z : SpaceTime) := -(velocityJacobian g z (v z))-Q z (directional (1,0) v z)
    ContDiff ℝ ∞ (fun x => g (t,x)) ∧ ContDiff ℝ ∞ (fun x => h (t,x)) := by
  intro Q g h
  have hQ : ContDiff ℝ ∞ (fun x => Q (t,x)) := hY.fderiv_right (by simp)
  have hg : ContDiff ℝ ∞ (fun x => g (t,x)) := (hQ.clm_apply hv).neg
  have hD : ContDiff ℝ ∞ (fun x => velocityJacobian g (t,x)) := hg.fderiv_right (by simp)
  exact ⟨hg,(hD.clm_apply hv).neg.sub (hQ.clm_apply hvt)⟩

theorem closedFlow_jacobianRates_spatial_contDiff {t : ℝ} {X v : SpaceTime → Space}
    (hM : ContDiff ℝ ∞ (fun x => velocityJacobian v (flowLift X (t,x))))
    (hN : ContDiff ℝ ∞ (fun x => materialDerivative v (velocityJacobian v) (flowLift X (t,x))))
    (hF : ContDiff ℝ ∞ (fun x => velocityJacobian X (t,x)))
    (hQ : ContDiff ℝ ∞ (fun x => inverseFlowJacobian X (t,x))) :
    let M := velocityJacobian v ∘ flowLift X
    let N := materialDerivative v (velocityJacobian v) ∘ flowLift X
    let F := velocityJacobian X
    let Q := inverseFlowJacobian X
    ContDiff ℝ ∞ (fun x => M (t,x)*F (t,x)) ∧
    ContDiff ℝ ∞ (fun x => (N (t,x)+M (t,x)*M (t,x))*F (t,x)) ∧
    ContDiff ℝ ∞ (fun x => -(Q (t,x)*M (t,x))) ∧
    ContDiff ℝ ∞ (fun x => Q (t,x)*(M (t,x)*M (t,x)-N (t,x))) := by
  intro M N F Q
  have hMM := hM.mul hM
  exact ⟨hM.mul hF,(hN.add hMM).mul hF,(hQ.mul hM).neg,hQ.mul (hMM.sub hN)⟩

end ChaplyginBlowup.Acoustic
