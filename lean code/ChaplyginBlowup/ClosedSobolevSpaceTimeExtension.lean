import ChaplyginBlowup.ClosedSobolevSpaceTimeExtensionWithWords
import ChaplyginBlowup.ClosedTimeSecondOrderExtension
import ChaplyginBlowup.ClosedSobolevSpaceTimeRegularity

/-! Extend the actual spatial Sobolev representatives in time. The value
and first two time jets on the closed slab are kept, and spatial
qualifications follow from the same finite weak derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff Topology

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 18000000 in
/-- Choose a jointly C² representative of the same closed Sobolev path.
The extended spatial words and time rates agree with the original L²
traces on every closed time slice. -/
theorem exists_joint_contDiffTwo_extension_of_sobolevTimePaths {T : ℝ} (hT : 0 < T)
    (U V W : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t))
    (hW : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hUV : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ))
    (hVW : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (V l)) (W l t) (Icc 0 T) (t:ℝ)) :
    ∃ F G H : List Space → ℝ → Space →ᵇ E,
      (∀ l (t : Icc (0:ℝ) T), (U l t : Space → E) =ᵐ[volume] (F l t : Space → E) ∧
        (V l t : Space → E) =ᵐ[volume] (G l t : Space → E) ∧
        (W l t : Space → E) =ᵐ[volume] (H l t : Space → E)) ∧
      (∀ l t, HasDerivAt (F l) (G l t) t ∧ HasDerivAt (G l) (H l t) t) ∧
      (∀ l t, ContDiff ℝ ∞ (F l t : Space → E) ∧ ContDiff ℝ ∞ (G l t : Space → E)) ∧
      ∀ l, ContDiff ℝ 2 (fun z : SpaceTime => F l z.1 z.2) := by
  obtain ⟨F,G,H,hRep,hRates,hSpatial,hJoint,_⟩ :=
    exists_joint_contDiffTwo_extension_with_spatialWords_of_sobolevTimePaths hT U V W hU hV hW hUV hVW
  exact ⟨F,G,H,hRep,hRates,hSpatial,hJoint⟩

namespace Acoustic

/-- The closed Sobolev data give a positive sound-speed extension on an
open neighborhood of the actual slab. Both original backgrounds are
identified pointwise on the closed slab, with smooth spatial slices. -/
theorem exists_positive_contDiffTwo_background_extension_of_timePaths
    {T : ℝ} (hT : 0 < T)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (U V W : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t))
    (hW : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hUV : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ))
    (hVW : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (V l)) (W l t) (Icc 0 T) (t:ℝ))
    (hc : ∀ t : Icc (0:ℝ) T, Continuous (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, Continuous (fun x => v (t,x)))
    (hU₀ : ∀ t : Icc (0:ℝ) T, (U [] t : Space → WithLp 2 (ℝ × Space)) =ᵐ[volume] fun x =>
      energyPairMap (c (t,x)-1,v (t,x)))
    (hc₀ : ∀ (t : Icc (0:ℝ) T) x, 0 < c (t,x)) :
    ∃ (c' : SpaceTime → ℝ) (v' : SpaceTime → Space) (O : Set SpaceTime),
      ContDiff ℝ 2 c' ∧ ContDiff ℝ 2 v' ∧ IsOpen O ∧ Icc 0 T ×ˢ univ ⊆ O ∧
      (∀ z ∈ O, 0 < c' z) ∧
      EqOn c' c (Icc 0 T ×ˢ univ) ∧ EqOn v' v (Icc 0 T ×ˢ univ) ∧
      (∀ t : ℝ, ContDiff ℝ ∞ (fun x => c' (t,x)) ∧ ContDiff ℝ ∞ (fun x => v' (t,x))) := by
  obtain ⟨F,G,H,hRep,_,hSlice,hJoint⟩ :=
    exists_joint_contDiffTwo_extension_of_sobolevTimePaths hT U V W hU hV hW hUV hVW
  let pr₁ := WithLp.fstL 2 ℝ ℝ Space
  let pr₂ := WithLp.sndL 2 ℝ ℝ Space
  let c' (z : SpaceTime) := pr₁ (F [] z.1 z.2)+1
  let v' (z : SpaceTime) := pr₂ (F [] z.1 z.2)
  have hc' : ContDiff ℝ 2 c' := (pr₁.contDiff.comp (hJoint [])).add contDiff_const
  have hv' : ContDiff ℝ 2 v' := pr₂.contDiff.comp (hJoint [])
  have hId (t : Icc (0:ℝ) T) (x : Space) : F [] t x = energyPairMap (c (t,x)-1,v (t,x)) := by
    have he := ((hRep [] t).1).symm.trans (hU₀ t)
    have hR : Continuous (fun x => energyPairMap (c (t,x)-1,v (t,x))) :=
      energyPairMap.continuous.comp (((hc t).sub continuous_const).prodMk (hv t))
    exact congrFun (Measure.eq_of_ae_eq he (F [] t).continuous hR) x
  have hce : EqOn c' c (Icc 0 T ×ˢ univ) := by
    intro z hz
    rw [show c' z = pr₁ (F [] z.1 z.2)+1 from rfl,hId ⟨z.1,hz.1⟩ z.2]
    change c z-1+1 = c z
    exact sub_add_cancel _ _
  have hve : EqOn v' v (Icc 0 T ×ˢ univ) := by
    intro z hz
    rw [show v' z = pr₂ (F [] z.1 z.2) from rfl,hId ⟨z.1,hz.1⟩ z.2]
    rfl
  refine ⟨c',v',c' ⁻¹' Ioi 0,hc',hv',isOpen_Ioi.preimage hc'.continuous,?_,fun _ h => h,
    hce,hve,?_⟩
  · intro z hz
    show 0 < c' z
    rw [hce hz]
    exact hc₀ ⟨z.1,hz.1⟩ z.2
  · intro t
    exact ⟨(pr₁.contDiff.comp (hSlice [] t).1).add contDiff_const,
      pr₂.contDiff.comp (hSlice [] t).1⟩

end Acoustic

end ChaplyginBlowup
