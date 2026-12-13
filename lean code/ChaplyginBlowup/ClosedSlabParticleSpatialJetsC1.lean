import ChaplyginBlowup.ClosedSlabJointFlow
import ChaplyginBlowup.PiolaKineticTimeBounds

/-! The genuine spatial derivatives of the particle flow are jointly
C¹ on the closed physical slab. The time derivative comes from the
differentiated path equation. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev EulerContinuousTimeIntegral

theorem particlePath_spatialJets_contDiffOn_one {T : ℝ} (hT : 0 < T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space)
    {X : SpaceTime → Space} {P : Space → Trace T Space} (hP : ContDiff ℝ ∞ P)
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (A.superposition (P x))) :
    ∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2)
      (Icc 0 T ×ˢ (univ : Set Space)) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let Y (t : ℝ) (x : Space) := traceExtension hT.le (P x) t
  let V (t : ℝ) (x : Space) := A.field (projIcc 0 T hT.le t) (Y t x)
  let J (n : ℕ) (z : SpaceTime) := iteratedFDeriv ℝ n (Y z.1) z.2
  let R (n : ℕ) (z : SpaceTime) := iteratedFDeriv ℝ n (V z.1) z.2
  have hJet := particleFlowSpatialJets_hasDerivWithinAt hT.le A hP hEq
  have hY (t : ℝ) : ContDiff ℝ ∞ (Y t) := by
    let E : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le t)
    change ContDiff ℝ ∞ (E ∘ P)
    exact E.contDiff.comp hP
  intro n
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Space) Space
  have hDeriv (t : I) (x : Space) :
      HasFDerivAt (fun a => J n (t,a)) (C (J (n+1) (t,x))) x := by
    have h := ((hY t).differentiable_iteratedFDeriv (m := n)
      (ENat.natCast_lt_of_coe_top_le_withTop (le_refl (∞ : ℕ∞ω)) n) x).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at h
    exact h
  have h := contDiffOn_one_of_closedSlab_partials hT (X := J n) (A := R n)
    (hJet n).2.1.continuousOn (C.continuous.comp_continuousOn ((hJet (n+1)).1.continuousOn))
    (fun t x => (hJet n).2.2 t t.property x) hDeriv
  apply h.congr
  intro z hz
  have he : Y z.1 = fun x => X (z.1,x) := funext fun x => by
    simpa only [Y,traceExtension,projIcc_of_mem hT.le hz.1] using hPX x ⟨z.1,hz.1⟩
  change iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2 = J n z
  rw [show J n z = iteratedFDeriv ℝ n (Y z.1) z.2 from rfl,he]

end ChaplyginBlowup.Acoustic
