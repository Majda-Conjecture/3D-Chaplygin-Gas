import ChaplyginBlowup.SoundJetFormula
import ChaplyginBlowup.SoundJointDerivative
import ChaplyginBlowup.TimeSobolevTrace

/-! The Hilbert solution's bounded continuous representatives and its
spatial and time derivative paths give a joint derivative. Thus the
physical local energy identity applies to the same mean solution. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 7200000 in
theorem soundMean_trace_contDiffOn_one {T : ℝ} (hT : 0 < T)
    (U D : Word → Trace T Cᵇ)
    (hUx : ∀ l t x, HasFDerivAt (U l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => U (i::l) t x)) x)
    (hUt : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U l))
      (D l t) (Icc 0 T) t) (l : Word) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let P (z : SpaceTime) := traceExtension hT.le (U l) z.1 z.2
    ContDiffOn ℝ 1 P S ∧
    ∀ (t : I) (x : Space), fderivWithin ℝ P S (t,x) (1,0) = D l t x ∧
      ∀ i, fderivWithin ℝ P S (t,x) (spatialDirection i) = U (i::l) t x := by
  intro I S P
  let A (z : SpaceTime) := traceExtension hT.le (D l) z.1 z.2
  let B (z : SpaceTime) := soundSpatialDifferential
    (fun i => traceExtension hT.le (U (i::l)) z.1 z.2)
  have hExt (V : Trace T Cᵇ) : Continuous (fun z : SpaceTime => traceExtension hT.le V z.1 z.2) :=
    continuous_eval.comp (((V.continuous.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd)
  have hA : Continuous A := hExt (D l)
  have hB : Continuous B := by
    have hCoe (i : Fin 3) : Continuous (fun z : SpaceTime => traceExtension hT.le (U (i::l)) z.1 z.2) :=
      hExt (U (i::l))
    exact continuous_finsetSum _ (fun i _ =>
      (smulRightL ℝ Space AcousticFibre (EuclideanSpace.proj i : Space →L[ℝ] ℝ)).continuous.comp (hCoe i))
  let F (z : SpaceTime) : SpaceTime →L[ℝ] AcousticFibre :=
    (fst ℝ ℝ Space).smulRight (A z)+(B z).comp (snd ℝ ℝ Space)
  have hF : Continuous F :=
    ((smulRightL ℝ SpaceTime AcousticFibre (fst ℝ ℝ Space)).continuous.comp hA).add
      (hB.clm_comp continuous_const)
  have hHas (z : SpaceTime) (hz : z ∈ S) : HasFDerivWithinAt P (F z) S z := by
    let t : I := ⟨z.1,hz.1⟩
    have ht : projIcc 0 T hT.le z.1 = t := projIcc_of_mem hT.le hz.1
    have hX : HasFDerivAt ((traceExtension hT.le (U l) z.1 : Cᵇ) : Space → AcousticFibre)
        (B z) z.2 := by
      simpa only [B,traceExtension,ht] using hUx l t z.2
    have h := hasFDerivWithinAt_eval_time_space (hUt l t) hX
    change HasFDerivWithinAt P
      ((fst ℝ ℝ Space).smulRight (D l t z.2)+(B z).comp (snd ℝ ℝ Space)) S z at h
    exact h.congr_fderiv (by simp only [F,A,traceExtension,ht])
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨?_,?_⟩
  · rw [show (1 : ℕ∞ω) = 0+1 by simp,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS]
    refine ⟨by simp,F,contDiffOn_zero.mpr hF.continuousOn,hHas⟩
  · intro t x
    have hE := (hHas (t,x) ⟨t.property,mem_univ x⟩).fderivWithin (hS _ ⟨t.property,mem_univ x⟩)
    rw [hE]
    constructor
    · simp [F,A,traceExtension,projIcc_of_mem hT.le t.property]
    · intro i
      change (0:ℝ) • A (t,x) + B (t,x) (axis i) = U (i::l) t x
      simpa only [zero_smul,zero_add,B,traceExtension,projIcc_of_mem hT.le t.property,
        Subtype.coe_eta] using soundSpatialDifferential_axis (fun j => U (j::l) t x) i

end ChaplyginBlowup.Acoustic
