import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.TimeTraceRestrictionDeriv

/-! Restrict the same physical Sobolev paths to an actual smaller
closed time window without choosing new spatial representatives. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- All three paths, their weak spatial derivatives and both endpoint
time relations restrict along the same closed-window inclusion. -/
def ClosedBackgroundSobolevPath.restrict_time
    {S T : ℝ} {hT : 0 < T} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : SpaceTime → E} {offset : E} (P : ClosedBackgroundSobolevPath hT f offset)
    (hS : 0 < S) (hST : S ≤ T) : ClosedBackgroundSobolevPath hS f offset := by
  refine {
    value := fun l => restrictTrace hST (P.value l)
    rate := fun l => restrictTrace hST (P.rate l)
    accel := fun l => restrictTrace hST (P.accel l)
    valueSpatial := fun k t => P.valueSpatial k ⟨t,⟨t.property.1,t.property.2.trans hST⟩⟩
    rateSpatial := fun k t => P.rateSpatial k ⟨t,⟨t.property.1,t.property.2.trans hST⟩⟩
    accelSpatial := fun k t => P.accelSpatial k ⟨t,⟨t.property.1,t.property.2.trans hST⟩⟩
    valueDeriv := fun l t => hasDerivWithinAt_restrictTrace hS.le hST (P.value l) t.property
      (P.valueDeriv l ⟨t,⟨t.property.1,t.property.2.trans hST⟩⟩)
    rateDeriv := fun l t => hasDerivWithinAt_restrictTrace hS.le hST (P.rate l) t.property
      (P.rateDeriv l ⟨t,⟨t.property.1,t.property.2.trans hST⟩⟩)
    represents := fun t => P.represents ⟨t,⟨t.property.1,t.property.2.trans hST⟩⟩ }

end ChaplyginBlowup.Acoustic
