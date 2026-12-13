import ChaplyginBlowup.TransverseForcedHistoryTrace
import ChaplyginBlowup.TimeTraceBilinearApplication
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The continuous representative of the same projected solution is
obtained by fixed time primitives and the actual inverse Gram trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open TimeSobolev

private theorem contDiffOn_fixedLinearReadout {D E F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set D} {n : ℕ∞ω}
    (A : E →L[ℝ] F) {f : D → E} (hf : ContDiffOn ℝ n f O) :
    ContDiffOn ℝ n (fun x => A (f x)) O := A.contDiff.comp_contDiffOn hf

private theorem contDiffOn_bilinearReadout {D E F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {O : Set D} {n : ℕ∞ω} (B : E →L[ℝ] F →L[ℝ] G)
    {a : D → E} {b : D → F} (ha : ContDiffOn ℝ n a O) (hb : ContDiffOn ℝ n b O) :
    ContDiffOn ℝ n (fun x => B (a x) (b x)) O :=
  (B.contDiff.comp_contDiffOn ha).clm_apply hb

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 14000000 in
theorem exists_transverseHistory_smoothReadout
    {T : ℝ} (hT : 0 < T) {O : Set D} {n : ℕ∞ω}
    (G J : D → TimeL2 T E →L[ℝ] TimeL2 T E) (f w : D → TimeL2 T E)
    (M N : D → Trace T (E →L[ℝ] E))
    (hG : ContDiffOn ℝ n G O) (hJ : ContDiffOn ℝ n J O)
    (hf : ContDiffOn ℝ n f O) (hw : ContDiffOn ℝ n w O) (hN : ContDiffOn ℝ n N O)
    (hInv₁ : ∀ x ∈ O, ∀ t z, N x t (M x t z) = z)
    (hInv₂ : ∀ x ∈ O, ∀ t z, M x t (N x t z) = z)
    (hGram : ∀ x ∈ O, (G x (w x) : ℝ → E) =ᵐ[timeMeasure T]
      fun t => (traceExtension hT.le (M x) t) (w x t))
    (hEq : ∀ x ∈ O, ∃ c : E, transverseHistoryOperator hT.le (G x) (J x) (w x)+
      timeBackwardIntegral hT.le (f x) = timeConstant T c) :
    let A (x : D) := transverseHistoryOperator hT.le (G x) (J x)
    let I := timeBackwardIntegral (E := E) hT.le
    let tot := totalTimeIntegral (E := E) hT.le
    let c (x : D) := T⁻¹ • tot (A x (w x)+I (f x))
    let d (x : D) := f x-J x (w x)
    ∃ W : D → Trace T E, ContDiffOn ℝ n W O ∧
      ∀ x ∈ O, traceToLp hT.le (W x) = w x ∧
        ∀ t : Icc (0:ℝ) T, M x t (W x t) = c x-tot (d x)+primitiveTrace hT.le (d x) t := by
  intro A I tot c d
  let op : (TimeL2 T E →L[ℝ] TimeL2 T E) →L[ℝ] (TimeL2 T E →L[ℝ] TimeL2 T E) :=
    (compL ℝ (TimeL2 T E) (TimeL2 T E) (TimeL2 T E)) I
  have hOp := contDiffOn_fixedLinearReadout (E := TimeL2 T E →L[ℝ] TimeL2 T E)
    (F := TimeL2 T E →L[ℝ] TimeL2 T E) op hJ
  have hA : ContDiffOn ℝ n A O := by
    change ContDiffOn ℝ n (G - fun x => op (J x)) O
    exact hG.sub hOp
  have hc : ContDiffOn ℝ n c O := by
    change ContDiffOn ℝ n (fun x => (T⁻¹ • tot) (A x (w x)+I (f x))) O
    exact contDiffOn_fixedLinearReadout (T⁻¹ • tot)
      ((hA.clm_apply hw).add (contDiffOn_fixedLinearReadout I hf))
  have hd : ContDiffOn ℝ n d O := hf.sub (hJ.clm_apply hw)
  let B : E →L[ℝ] Trace T E := ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)
  let V : TimeL2 T E →L[ℝ] Trace T E := primitiveTrace hT.le-B.comp tot
  let W (x : D) : Trace T E := traceClmApply T (N x) (B (c x)+V (d x))
  have hBlocks : ContDiffOn ℝ n (fun x => B (c x)+V (d x)) O :=
    (contDiffOn_fixedLinearReadout B hc).add (contDiffOn_fixedLinearReadout V hd)
  have hNW : ContDiffOn ℝ n W O := contDiffOn_bilinearReadout (traceClmApply T) hN hBlocks
  refine ⟨W,hNW,?_⟩
  intro x hx
  obtain ⟨c₀,hc₀⟩ := hEq x hx
  have hcEq : c x = c₀ := by
    change T⁻¹ • tot (A x (w x)+I (f x)) = c₀
    rw [hc₀,totalTimeIntegral_timeConstant,smul_smul,inv_mul_cancel₀ hT.ne',one_smul]
  obtain ⟨W₀,hW₀,hM₀⟩ := exists_transverseForcedHistory_continuous_of_projection
    hT.le (G x) (J x) (M x) (N x) (hInv₁ x hx) (hInv₂ x hx)
    (f x) (w x) c₀ (hGram x hx) hc₀
  have hRep : W x = W₀ := by
    apply ContinuousMap.ext
    intro t
    have he : (B (c x)+V (d x)) t = M x t (W₀ t) := by
      change c x+(primitiveTrace hT.le (d x) t-tot (d x)) = M x t (W₀ t)
      rw [hM₀ t,hcEq]
      change c₀+(primitiveTrace hT.le (d x) t-tot (d x)) =
        c₀-tot (d x)+primitiveTrace hT.le (d x) t
      abel
    change N x t ((B (c x)+V (d x)) t) = W₀ t
    rw [he,hInv₁ x hx]
  refine ⟨?_,?_⟩
  · rw [hRep]
    exact Lp.ext ((traceToLp_ae hT.le W₀).trans hW₀.symm)
  · rw [hRep,hcEq]
    exact hM₀

end ChaplyginBlowup.Ray
