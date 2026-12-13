import ChaplyginBlowup.ScaledSlabTimeJetGraph

/-! On a nondegenerate slab the first continuous value determines every
coordinate of the actual normalized time derivative graph. -/

noncomputable section

open Set
namespace ChaplyginBlowup.TimeSobolev

variable {q : ℕ} {H : Fin (q+1) → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]

set_option maxHeartbeats 3000000 in
theorem scaledSlabTimeJetGraph_eq_of_first {T freq : ℝ} (hT : 0 < T) (hf : freq ≠ 0)
    (lower : ∀ i : Fin q, H i.castSucc →L[ℝ] H i.succ)
    (U V : scaledSlabTimeJetGraph hT.le freq lower)
    (h₀ : U.1 (0:Fin (q+1)) = V.1 (0:Fin (q+1))) :
    U = V := by
  apply Subtype.ext
  funext i
  induction i using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    apply ContinuousMap.ext
    intro t
    have hU := hasDerivWithinAt_of_scaledSlabTimeJetGraph hT.le freq lower U i t
    have hV := hasDerivWithinAt_of_scaledSlabTimeJetGraph hT.le freq lower V i t
    rw [ih] at hU
    have ht : UniqueDiffWithinAt ℝ (Icc 0 T) (t:ℝ) := uniqueDiffOn_Icc hT _ t.property
    have hEq := (HasDerivWithinAt.derivWithin hU ht).symm.trans (HasDerivWithinAt.derivWithin hV ht)
    have hh := congrArg (fun x : H i.succ => freq⁻¹ • x) hEq
    simpa only [smul_smul,inv_mul_cancel₀ hf,one_smul] using hh

end ChaplyginBlowup.TimeSobolev
