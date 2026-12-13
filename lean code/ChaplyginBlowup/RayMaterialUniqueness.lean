import ChaplyginBlowup.ClosedSlabParameterPaths
import ChaplyginBlowup.LinearPathUniqueness
import ChaplyginBlowup.MomentumTime

/-! Uniqueness on the physical slab follows by reading two solutions
along the same particle path and applying the Volterra uniqueness law. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Ray

open Acoustic TimeSobolev

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 9000000 in
theorem particleMaterial_eqOn_of_sameCauchyProblem {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {B : SpaceTime → E →L[ℝ] E} {F U V : SpaceTime → E} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ 1 X S →
    (∀ t ∈ I, ∀ x, ∃ a, X (t,a) = x) →
    (∀ t ∈ I, ∀ a, HasDerivWithinAt (fun s => X (s,a)) (v (t,X (t,a))) I t) →
    ContinuousOn B S → ContinuousOn F S →
    DifferentiableOn ℝ U S → DifferentiableOn ℝ V S →
    (∀ z ∈ S, fderivWithin ℝ U S z (1,v z) = B z (U z)+F z) →
    (∀ z ∈ S, fderivWithin ℝ V S z (1,v z) = B z (V z)+F z) →
    (∀ x, U (0,x) = V (0,x)) → EqOn U V S := by
  intro I S hX hOnto hFlow hB hF hU hV hUE hVE hUV
  let P (z : SpaceTime) : SpaceTime := (z.1,X z)
  have hP : ContinuousOn P S := continuous_fst.continuousOn.prodMk hX.continuousOn
  have hMap : MapsTo P S S := fun _ hz => ⟨hz.1,mem_univ _⟩
  let C := closedSlabParameterPath (hB.comp hP hMap)
  let G := closedSlabParameterPath (hF.comp hP hMap)
  have hRead (W : SpaceTime → E) (hW : DifferentiableOn ℝ W S)
      (hWE : ∀ z ∈ S, fderivWithin ℝ W S z (1,v z) = B z (W z)+F z) (a : Space) :
      closedSlabParameterPath (hW.continuousOn.comp hP hMap) a =
        linearPathSolution hT.le (C a) (G a) (W (0,X (0,a))) := by
    let A := closedSlabParameterPath (hW.continuousOn.comp hP hMap)
    refine eq_linearPathSolution_of_hasDerivWithinAt hT.le (C a) (G a)
      (W (0,X (0,a))) (A a) rfl (fun t => ?_)
    let z : SpaceTime := (t,X (t,a))
    have hz : z ∈ S := ⟨t.property,mem_univ _⟩
    have hm : MapsTo (fun s : ℝ => (s,X (s,a))) I S := fun _ hs => ⟨hs,mem_univ _⟩
    have h := ((hW z hz).hasFDerivWithinAt).comp_hasDerivWithinAt
      (t:ℝ) ((hasDerivWithinAt_id (t:ℝ) I).prodMk (hFlow t t.property a)) hm
    change HasDerivWithinAt (fun s : ℝ => W (s,X (s,a)))
      (fderivWithin ℝ W S z (1,v z)) I (t:ℝ) at h
    rw [hWE z hz] at h
    refine h.congr_of_mem (fun s hs => ?_) t.property
    rw [traceExtension,projIcc_of_mem hT.le hs]
    rfl
  rintro ⟨t,x⟩ hz
  obtain ⟨a,ha⟩ := hOnto t hz.1 x
  have hUread := hRead U hU hUE a
  have hVread := hRead V hV hVE a
  rw [hUV (X (0,a)),← hVread] at hUread
  have h := congrArg (fun A : Trace T E => A ⟨t,hz.1⟩) hUread
  change U (t,X (t,a)) = V (t,X (t,a)) at h
  simpa only [ha] using h

end ChaplyginBlowup.Ray
