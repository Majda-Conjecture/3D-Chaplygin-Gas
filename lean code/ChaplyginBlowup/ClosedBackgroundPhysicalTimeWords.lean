import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.OrderedPhysicalSobolevTimeDerivative

/-! The rates of the closed Sobolev path are the time derivatives of
the same physical spatial words, including the end slices. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

theorem ClosedBackgroundSobolevPath.hasDerivWithinAt_physical_word
    {T : ℝ} {hT : 0 < T}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : SpaceTime → E} {offset : E} (P : ClosedBackgroundSobolevPath hT f offset)
    (hf : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ f (t,x))
    (hfS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => f (t,x)))
    (w : List Space) (t : Icc (0:ℝ) T) (x : Space) :
    HasDerivWithinAt
      (fun r => orderedDerivative w (fun y => f (projIcc 0 T hT.le r,y)) x)
      (orderedDerivative w (fun y => directional (1,0) f (t,y)) x) (Icc 0 T) t := by
  obtain ⟨u,g,hRep,hu,hSlice,hRate,_,_,_⟩ :=
    exists_joint_sobolevTimePath_with_spatialTensors hT P.value P.rate P.accel
      P.valueSpatial P.rateSpatial P.accelSpatial P.valueDeriv P.rateDeriv
  let a (r : Icc (0:ℝ) T) (y : Space) := f (r,y)-offset
  let b (r : Icc (0:ℝ) T) (y : Space) := g (r,y)
  have ha (r : Icc (0:ℝ) T) : ContDiff ℝ ∞ (a r) := (hfS r).sub contDiff_const
  have hb (r : Icc (0:ℝ) T) : ContDiff ℝ ∞ (b r) := (hSlice r).2
  have hValue (r : Icc (0:ℝ) T) : (fun y => u (r,y)) = a r :=
    Measure.eq_of_ae_eq ((hRep r).1.symm.trans (P.represents r))
      (hSlice r).1.continuous (ha r).continuous
  have hTime (r : Icc (0:ℝ) T) : (fun y => directional (1,0) f (r,y)) = b r := by
    funext y
    have hu' := (slice_derivative (hu.differentiable (by norm_num) ((r:ℝ),y))).hasDerivWithinAt
      (s := Icc 0 T)
    have hf' := ((slice_derivative (hf r y)).sub_const offset).hasDerivWithinAt (s := Icc 0 T)
    have he : EqOn (fun s : ℝ => u (s,y)) (fun s => f (s,y)-offset) (Icc 0 T) :=
      fun s hs => congrFun (hValue ⟨s,hs⟩) y
    have h := ((uniqueDiffOn_Icc hT) r r.property).eq_deriv _
      hf' (hu'.congr he.symm (he r.property).symm)
    exact h.trans (congrFun hRate (r,y))
  have hd := hasDerivWithinAt_orderedPhysicalSobolevWords hT P.value P.rate
    P.valueSpatial P.rateSpatial P.valueDeriv a b ha hb P.represents (fun r => (hRep r).2) w t x
  have hd' := hd.add_const (orderedDerivative w (fun _ : Space => offset) x)
  rw [hTime t]
  have he (r : ℝ) : orderedDerivative w (fun y => f (projIcc 0 T hT.le r,y)) x =
      orderedDerivative w (a (projIcc 0 T hT.le r)) x+
        orderedDerivative w (fun _ : Space => offset) x := by
    let s := projIcc 0 T hT.le r
    have hSliceEq : (fun y => f (s,y)) = fun y => a s y+offset :=
      funext fun y => (sub_add_cancel (f (s,y)) offset).symm
    rw [hSliceEq]
    exact orderedDerivative_add isOpen_univ w (ha s).contDiffOn contDiff_const.contDiffOn (mem_univ x)
  simpa only [he] using hd'

end ChaplyginBlowup.Acoustic
