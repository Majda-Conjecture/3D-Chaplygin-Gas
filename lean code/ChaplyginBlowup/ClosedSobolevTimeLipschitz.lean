import ChaplyginBlowup.ClosedSobolevSpaceTimeExtensionWithWords
import ChaplyginBlowup.SpatialWeakOrderedProduct

/-! The closed Sobolev time paths give uniform time Lipschitz bounds on
the original representative and its spatial derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff NNReal

namespace ChaplyginBlowup
open Acoustic TimeSobolev

set_option maxHeartbeats 8000000 in
theorem exists_closed_time_lipschitz_value_and_fderiv_of_sobolevTimePaths
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) (f : SpaceTime → E)
    (U V W : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t))
    (hV : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => V l t))
    (hW : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => W l t))
    (hUV : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ))
    (hVW : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (V l)) (W l t) (Icc 0 T) (t:ℝ))
    (hf : ∀ t : Icc (0:ℝ) T, Continuous (fun x => f (t,x)))
    (hRep : ∀ t : Icc (0:ℝ) T, (U [] t : Space → E) =ᵐ[volume] (fun x => f (t,x))) :
    ∃ L K : ℝ≥0,
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖f (t,x)-f (s,x)‖ ≤ L*dist t s) ∧
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
        ‖fderiv ℝ (fun y => f (t,y)) x-fderiv ℝ (fun y => f (s,y)) x‖ ≤ K*dist t s) := by
  let I := Icc (0:ℝ) T
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨F,G,H,hTrace,hRates,_,_,hWords⟩ :=
    exists_joint_contDiffTwo_extension_with_spatialWords_of_sobolevTimePaths hT U V W hU hV hW hUV hVW
  have hEq (t : ℝ) (ht : t ∈ I) : (F [] t : Space → E) = fun x => f (t,x) :=
    Measure.eq_of_ae_eq ((hTrace [] ⟨t,ht⟩).1.symm.trans (hRep ⟨t,ht⟩))
      (F [] t).continuous (hf ⟨t,ht⟩)
  have hPath (l : List Space) : ∃ K : ℝ≥0, LipschitzOnWith K (F l) I := by
    have hg : Continuous (G l) := continuous_iff_continuousAt.mpr fun t =>
      ((hRates l t).2).continuousAt
    obtain ⟨M,hM⟩ := (isCompact_range (hg.norm.comp continuous_subtype_val :
      Continuous (fun t : I => ‖G l t‖))).bddAbove
    let K : ℝ≥0 := ⟨max M 0,le_max_right M 0⟩
    refine ⟨K,(convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t _ => ((hRates l t).1).hasDerivWithinAt) ?_⟩
    intro t ht
    exact NNReal.coe_le_coe.mp ((hM ⟨⟨t,ht⟩,rfl⟩).trans (le_max_left _ _))
  choose C hC using hPath
  have hBound (l : List Space) (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ I) (x : Space) :
      ‖F l t x-F l s x‖ ≤ (C l:ℝ)*dist t s := by
    have he := (F l t-F l s).norm_coe_le_norm x
    have h := (hC l).dist_le_mul t ht s hs
    rw [dist_eq_norm (F l t) (F l s)] at h
    exact he.trans h
  refine ⟨C [],∑ i : Fin 3, C [axis i],?_,?_⟩
  · intro t ht s hs x
    simpa only [hEq t ht,hEq s hs] using hBound [] t ht s hs x
  · intro t ht s hs x
    have hd (t : ℝ) (ht : t ∈ I) (i : Fin 3) :
        fderiv ℝ (fun y => f (t,y)) x (axis i) = F [axis i] t x := by
      rw [← hEq t ht]
      exact (congrFun (hWords [axis i] t) x).symm
    calc
      _ ≤ ∑ i : Fin 3, ‖(fderiv ℝ (fun y => f (t,y)) x-
          fderiv ℝ (fun y => f (s,y)) x) (axis i)‖ := opNorm_le_sum_axis _
      _ ≤ ∑ i : Fin 3, (C [axis i]:ℝ)*dist t s := Finset.sum_le_sum fun i _ => by
        simpa only [sub_apply,hd t ht i,hd s hs i] using hBound [axis i] t ht s hs x
      _ = _ := by rw [NNReal.coe_sum,Finset.sum_mul]

end ChaplyginBlowup
