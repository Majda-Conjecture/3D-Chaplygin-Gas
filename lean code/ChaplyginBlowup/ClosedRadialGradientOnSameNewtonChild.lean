import ChaplyginBlowup.ExactOuterNextPacketWindow
import ChaplyginBlowup.SeedClosedNewtonSolution
import ChaplyginBlowup.SmoothLinearPathJoint

/-! Section 6.5 bounds both spatial gradient differences even at the right
endpoint of the corrected packet. Use the closed regularity of this Newton
solution and the strict inclusion in its parent's existence interval. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 1600000 in
private theorem continuousOn_sliceDerivativeNorm {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T)
    {f : ℝ × V → E} (hf : ContDiffOn ℝ ∞ f (Icc (0:ℝ) T ×ˢ (univ : Set V))) (x : V) :
    ContinuousOn (fun t : ℝ => ‖fderiv ℝ (fun y => f (t,y)) x‖) (Icc 0 T) := by
  let slab := Icc (0:ℝ) T ×ˢ (univ : Set V)
  let jet (p : ℝ × V) := iteratedFDeriv ℝ 1 (fun y => f (p.1,y)) p.2
  let atX (t : ℝ) : ℝ × V := (t,x)
  have hj : ContinuousOn jet slab :=
    (contDiffOn_spatialSliceJets_of_closedSlab (E := V) (V := E) hT hf 1).continuousOn
  have onLine : Continuous atX := continuous_id.prodMk continuous_const
  have inside : MapsTo atX (Icc 0 T) slab := fun _ ht => ⟨ht,mem_univ x⟩
  have normOnLine : ContinuousOn (fun t : ℝ => ‖jet (atX t)‖) (Icc 0 T) :=
    hj.norm.comp onLine.continuousOn inside
  exact normOnLine.congr (fun t _ => (norm_iteratedFDeriv_one (𝕜 := ℝ) (x := x) (fun y => f (t,y))).symm)

/-- The original update's own envelope remains valid on its whole closed
physical slab, including the child's stopping time. -/
theorem exists_closed_radial_gradient_on_same_newton_child :
    ∃ threshold : ℝ, 2 ≤ threshold ∧ ∀ {μ z shear cost aw R err : ℝ} {n q k : ℕ}
      {parent : ExactOuterLayer μ z n} {child : ExactOuterLayer μ z (n+1)}
      {trial : SpaceTime → SoundState}
      (step : ExactOuterLayerUpdate q shear cost parent child)
      (corr : ClosedSeedNewtonSolution trial parent.nextPacketStop aw R err k),
      0 < μ → threshold ≤ z → child.flow = corr.flow →
      ∀ t ∈ Icc (0:ℝ) parent.nextPacketStop, ∀ x,
        ‖fderiv ℝ (fun y => child.flow.v t y - parent.flow.v t y) x‖ +
          ‖fderiv ℝ (fun y => (child.flow.ρ t y)⁻¹ - (parent.flow.ρ t y)⁻¹) x‖ ≤ step.envelope ‖x‖ := by
  obtain ⟨Z, hZ, window⟩ := exists_exact_outer_next_packet_window_threshold
  refine ⟨Z, hZ, ?_⟩
  intro μ z shear cost aw R err n q k parent child trial step corr hμ hz same t ht x
  let T := parent.nextPacketStop
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  have hT : 0 < T := corr.solves.positiveTime
  have stop : child.target + 6 * outerSlowWidth z (n+1)/μ = T :=
    congrArg (fun s : ℝ => s + 6 * outerSlowWidth z (n+1)/μ) step.nextTarget
  have strictlyInside := (window hμ hz parent).2.2.2.2
  have subset : S ⊆ Ico (0:ℝ) (parent.target + 6 * outerSlowWidth z n/μ) ×ˢ (univ : Set Space) :=
    Set.prod_mono (fun _ h => ⟨h.1, h.2.trans_lt strictlyInside⟩) Subset.rfl
  have childSmooth : ContDiffOn ℝ ∞ (fun w : SpaceTime => (child.flow.v w.1 w.2, (child.flow.ρ w.1 w.2)⁻¹)) S := by
    rw [same]
    exact corr.closedSmooth
  have parentC : ContDiffOn ℝ ∞ (fun w : SpaceTime => (parent.flow.ρ w.1 w.2)⁻¹) S :=
    (parent.solves.smoothRho.inv (fun w hw => (parent.solves.positiveRho w.1 hw.1 w.2).ne')).mono subset
  let vDiff (w : SpaceTime) := child.flow.v w.1 w.2 - parent.flow.v w.1 w.2
  let cDiff (w : SpaceTime) := (child.flow.ρ w.1 w.2)⁻¹ - (parent.flow.ρ w.1 w.2)⁻¹
  have velocity : ContDiffOn ℝ ∞ vDiff S := childSmooth.fst.sub (parent.solves.smoothV.mono subset)
  have sound : ContDiffOn ℝ ∞ cDiff S := childSmooth.snd.sub parentC
  let grad (s : ℝ) := ‖fderiv ℝ (fun y => vDiff (s,y)) x‖ + ‖fderiv ℝ (fun y => cDiff (s,y)) x‖
  have time : ContinuousOn grad (Icc 0 T) :=
    (continuousOn_sliceDerivativeNorm hT velocity x).add (continuousOn_sliceDerivativeNorm hT sound x)
  have before (s : ℝ) (hs : s ∈ Ico 0 T) : grad s ≤ step.envelope ‖x‖ :=
    step.radialGradient s ⟨hs.1, hs.2.trans_eq stop.symm⟩ x
  exact le_on_closure (g := fun _ => step.envelope ‖x‖) before
    (by simpa only [closure_Ico hT.ne] using time) continuousOn_const
    (by simpa only [closure_Ico hT.ne] using ht)

end ChaplyginBlowup.Seed
