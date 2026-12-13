import ChaplyginBlowup.PhysicalFlowCoefficientPath

/-! Bounded spatial multipliers from actual derivatives on the closed slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal Topology BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem hasDerivAt_boundedSpatialPath_of_within {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) (f : SpaceTime → E) (A D : Icc (0:ℝ) T → (Space →ᵇ E))
    (hA : Continuous A) (hD : Continuous D) (hRep : ∀ t x, A t x = f (t,x))
    (hd : ∀ t : Icc (0:ℝ) T, ∀ x, HasDerivWithinAt (fun s => f (s,x)) (D t x) (Icc 0 T) (t:ℝ))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => A (projIcc 0 T hT s)) (D ⟨t,Ioo_subset_Icc_self ht⟩) t := by
  let U : Trace T (Space →ᵇ E) := ⟨A,hA⟩
  let V : Trace T (Space →ᵇ E) := ⟨D,hD⟩
  let ev (x : Space) : (Space →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM (β := E) ℝ x
  have sep : Function.Injective (fun u : Space →ᵇ E => fun x => ev x u) := by
    intro u v huv
    apply BoundedContinuousFunction.ext
    exact fun x => congrFun huv x
  have obs (x : Space) (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => ev x (traceExtension hT U r)) (ev x (V ⟨s,hs.1.le,hs.2.le⟩)) s := by
    apply ((hd ⟨s,Ioo_subset_Icc_self hs⟩ x).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    change A (projIcc 0 T hT r) x = f (r,x)
    rw [projIcc_of_mem hT (Ioo_subset_Icc_self hr),hRep]
  exact (hasDerivWithinAt_trace_of_separating_observations hT U V ev sep obs
    ⟨t,Ioo_subset_Icc_self ht⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Pointwise motion with uniformly bounded speed gives a continuous
curve in the uniform spatial norm, including both endpoints. -/
theorem exists_boundedSpatialPath_of_within_timeBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (f d : SpaceTime → E) {M K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ t : Icc (0:ℝ) T, Continuous (fun x => f (t,x)))
    (hM : ∀ t : Icc (0:ℝ) T, ∀ x, ‖f (t,x)‖ ≤ M)
    (hd : ∀ t : Icc (0:ℝ) T, ∀ x, HasDerivWithinAt (fun s => f (s,x)) (d (t,x)) (Icc 0 T) (t:ℝ))
    (hBound : ∀ t : Icc (0:ℝ) T, ∀ x, ‖d (t,x)‖ ≤ K) :
    ∃ A : Icc (0:ℝ) T → Space →ᵇ E, Continuous A ∧ ∀ t x, A t x = f (t,x) := by
  let A (t : Icc (0:ℝ) T) := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f (t,x)) (hf t) M (hM t)
  refine ⟨A,?_,fun _ _ => rfl⟩
  have hLip : LipschitzWith ⟨K,hK⟩ A := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply (BoundedContinuousFunction.dist_le (mul_nonneg hK dist_nonneg)).2
    intro x
    have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => f (u,x)) (f' := fun u => d (u,x))
      (fun u hu => hd ⟨u,hu⟩ x) (fun u hu => hBound ⟨u,hu⟩ x)
      t.property s.property
    change dist (f (s,x)) (f (t,x)) ≤ K*dist (s:ℝ) (t:ℝ)
    simpa only [dist_eq_norm] using h
  exact hLip.continuous

theorem particleFlow_timeLipschitz_of_closedPaths {T : ℝ} {X v : SpaceTime → Space}
    (hX : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt
      (fun s => X (s,x)) (v (t,X (t,x))) (Icc 0 T) (t:ℝ))
    {L : ℝ≥0} (hL : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ L) (x : Space) :
    LipschitzWith L (fun t : Icc (0:ℝ) T => X (t,x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => X (r,x)) (f' := fun r => v (r,X (r,x)))
    (fun r hr => hX ⟨r,hr⟩ x) (fun r hr => hL ⟨r,hr⟩ _) t.property s.property
  change dist (X ((s:ℝ),x)) (X ((t:ℝ),x)) ≤ (L:ℝ)*dist (s:ℝ) (t:ℝ)
  simpa only [dist_eq_norm] using h

end ChaplyginBlowup.Acoustic
