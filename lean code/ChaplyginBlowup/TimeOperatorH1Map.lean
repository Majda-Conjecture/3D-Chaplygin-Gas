import ChaplyginBlowup.TimeOperatorTrace
import ChaplyginBlowup.SlabOperatorCalculus

/-! A single bounded linear map realizes multiplication by the actual
time-dependent matrix on the full time H¹ space. It preserves both endpoint
traces and the zero-endpoint subspace used for fixed-carrier variations. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Construct one linear H¹ map for every path, with its actual coefficient,
weak product derivative and both endpoint values. Only C¹ time data are used. -/
theorem exists_H1_timeOperator_map {T : ℝ} (hT : 0 < T)
    (A B : ℝ → E →L[ℝ] F)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hAB : ∀ t ∈ Ioo 0 T, HasDerivAt A (B t) t) :
    ∃ L : H1 (E := E) T →L[ℝ] H1 (E := F) T,
      ∀ u : H1 (E := E) T,
        (∀ t : Icc (0:ℝ) T, trace hT (L u) t = A t (trace hT u t)) ∧
        (((L u : Graph T F).fst : ℝ → F) =ᵐ[timeMeasure T]
          fun t => A t ((u : Graph T E).fst t)) ∧
        (((L u : Graph T F).snd : ℝ → F) =ᵐ[timeMeasure T]
          fun t => B t ((u : Graph T E).fst t)+A t ((u : Graph T E).snd t)) ∧
        ((u : Graph T E) ∈ H10 (E := E) T → (L u : Graph T F) ∈ H10 (E := F) T) := by
  obtain ⟨M,hM⟩ := exists_timeOperator_action A hA
  obtain ⟨N,hN⟩ := exists_timeOperator_action B hB
  let P : Graph T E →L[ℝ] Graph T F := timeOperatorProductGraph M N
  let L : H1 (E := E) T →L[ℝ] H1 (E := F) T :=
    (P.comp (H1 (E := E) T).subtypeL).codRestrict (H1 (E := F) T)
      (fun u => timeOperatorProductGraph_mem_H1 hT A B hA hB hAB M N hM hN u.property)
  have hValue (u : H1 (E := E) T) :
      ((L u : Graph T F).fst : ℝ → F) =ᵐ[timeMeasure T]
        fun t => A t ((u : Graph T E).fst t) := hM (u : Graph T E).fst
  refine ⟨L,fun u => ⟨trace_eq_timeOperator_apply hT A hA u (L u) (hValue u),
    hValue u,?_,?_⟩⟩
  · change ((N (u : Graph T E).fst+M (u : Graph T E).snd : TimeL2 T F) : ℝ → F) =ᵐ[timeMeasure T] _
    filter_upwards [Lp.coeFn_add (N (u : Graph T E).fst) (M (u : Graph T E).snd),
      hN (u : Graph T E).fst,hM (u : Graph T E).snd] with t hadd hn hm
    exact hadd.trans (congrArg₂ (·+·) hn hm)
  · intro hu
    exact timeOperatorProductGraph_mem_H10 hT A B hA hB hAB M N hM hN hu

end ChaplyginBlowup.TimeSobolev
