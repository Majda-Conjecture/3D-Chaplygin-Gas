import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.RayFromParticleFlow

/-! The inverse-transpose phase equation on the very same flow, using the
one-sided variational rate at each endpoint. -/

noncomputable section
open Set ContinuousLinearMap EulerLinearDuhamel

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem ClosedSlabFlowRegularity.phase_rate {T : ℝ} {X v : SpaceTime → Space}
    (h : ClosedSlabFlowRegularity T X v) (hT : 0 ≤ T) (n a : Space) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => transportedPhaseCovector X n (s,a))
      (-(velocityJacobian v (flowLift X (t,a))).adjoint (transportedPhaseCovector X n (t,a)))
      (Icc 0 T) (t:ℝ) := by
  obtain ⟨B,U,hB,_,hInv⟩ := exists_flowJacobianEvolution_of_closedRates hT h a
  let L := (ContinuousLinearMap.apply ℝ Space n).comp
    (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (U.backward_derivative t)
  change HasDerivWithinAt (fun s => L (extendPath T hT U.backward s))
    ((-((U.backward t).comp (B t))).adjoint n) (Icc 0 T) (t:ℝ) at hd
  rw [hInv t,hB t] at hd
  simp only [map_neg,neg_apply,adjoint_comp,comp_apply] at hd
  refine hd.congr_of_mem ?_ t.property
  intro r hr
  change transportedPhaseCovector X n (r,a) =
    (U.backward (projIcc 0 T hT r)).adjoint n
  rw [projIcc_of_mem hT hr,hInv]
  rfl

end ChaplyginBlowup.Acoustic
