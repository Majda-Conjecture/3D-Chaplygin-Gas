import ChaplyginBlowup.LinearEvolutionFrozenTraceDifference
import ChaplyginBlowup.FrozenParameterSolutionSmooth

/-! The physical continuation retains parameter smoothness. The local
formula is obtained from the exact difference equation for the same
activated solution maps. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup ChaplyginBlowup.TimeSobolev

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {hT : 0 ≤ T}

set_option maxHeartbeats 12600000 in
theorem exists_smooth_anchoredForcingTraceMap {O : Set D} (hO : IsOpen O)
    (s : Icc (0:ℝ) T) (B : D → Trace T (E →L[ℝ] E)) (hB : ContDiffOn ℝ ∞ B O)
    (U : ∀ x, Evolution T hT (B x)) :
    ∃ M : D → (E × Trace T E) →L[ℝ] Trace T E, ContDiffOn ℝ ∞ M O ∧
      ∀ (x : D) (a : E) (f : Trace T E), M x (a,f) s = a ∧ ∀ t : Icc (0:ℝ) T,
        HasDerivWithinAt (traceExtension hT (M x (a,f)))
          (B x t (M x (a,f) t)+f t) (Icc 0 T) (t:ℝ) := by
  classical
  choose M hM using fun x => (U x).exists_anchoredForcingTraceMap s
  let L := Trace T E
  let inj : L →L[ℝ] (E × L) := ContinuousLinearMap.inr ℝ E L
  let K (x : D) : Trace T (E →L[ℝ] E) →L[ℝ] (L →L[ℝ] L) :=
    ((compL ℝ L L L) ((M x).comp inj)).comp (traceClmApply (E := E) (F := E) T)
  have hDiff (x : D) (_hx : x ∈ O) (y : D) (_hy : y ∈ O) :
      M y-M x = (K x (B y-B x)).comp (M y) := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨a,f⟩ := z
    have h := (U x).forcedTrace_frozenDifference_eq s (M x) (hM x)
      f f (M x (a,f)) (M y (a,f)) 1 (hM x a f).2 (hM y a f).2
    simp only [one_smul,(hM x a f).1,(hM y a f).1,sub_self,zero_add] at h
    change M y (a,f)-M x (a,f) = M x (0,traceClmApply T (B y-B x) (M y (a,f)))
    exact h
  exact ⟨M,contDiffOn_of_frozen_parameter_difference hO B M K hB hDiff,hM⟩

set_option maxHeartbeats 6400000 in
theorem contDiffOn_of_anchoredForcedTrace {O : Set D} (hO : IsOpen O)
    (s : Icc (0:ℝ) T) (B : D → Trace T (E →L[ℝ] E)) (i : D → E) (g W : D → Trace T E)
    (hB : ContDiffOn ℝ ∞ B O) (hi : ContDiffOn ℝ ∞ i O) (hg : ContDiffOn ℝ ∞ g O)
    (U : ∀ x, Evolution T hT (B x))
    (hInit : ∀ x ∈ O, W x s = i x)
    (hRate : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (W x))
      (B x t (W x t)+g x t) (Icc 0 T) (t:ℝ)) : ContDiffOn ℝ ∞ W O := by
  obtain ⟨M,hM,hTrace⟩ := exists_smooth_anchoredForcingTraceMap hO s B hB U
  have hEq (x : D) (hx : x ∈ O) : W x = M x (i x,g x) :=
    (U x).forcedTrace_eq_of_value (g x) _ _ s ((hInit x hx).trans (hTrace x (i x) (g x)).1.symm)
      (hRate x hx) (hTrace x (i x) (g x)).2
  exact (hM.clm_apply (hi.prodMk hg)).congr hEq

end EulerLinearDuhamel.Evolution
