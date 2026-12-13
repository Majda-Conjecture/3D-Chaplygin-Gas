import ChaplyginBlowup.ScaledSlabTimeJetGraph

/-! A compatible coordinate map acts on the closed time graph and retains
its exact normalized time derivatives. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.TimeSobolev

variable {q : ℕ} {H K : Fin (q+1) → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℝ (K i)] [∀ i, CompleteSpace (K i)]

set_option maxHeartbeats 3000000 in
theorem map_mem_scaledSlabTimeJetGraph {T freq : ℝ} (hT : 0 ≤ T)
    (L : ∀ i : Fin q, H i.castSucc →L[ℝ] H i.succ)
    (L' : ∀ i : Fin q, K i.castSucc →L[ℝ] K i.succ)
    (P : ∀ i, H i →L[ℝ] K i)
    (hP : ∀ (i : Fin q) (x : H i.castSucc), L' i (P i.castSucc x) = P i.succ (L i x))
    (U : scaledSlabTimeJetGraph hT freq L) :
    (fun i => (⟨P i,(P i).continuous⟩ : C(H i,K i)).comp (U.1 i)) ∈ scaledSlabTimeJetGraph hT freq L' := by
  apply mem_scaledSlabTimeJetGraph_of_hasDerivWithinAt hT freq L'
  intro i t
  have h := hasDerivWithinAt_of_scaledSlabTimeJetGraph hT freq L U i t
  have hh : HasDerivWithinAt
      (fun s => P i.succ (L i (traceExtension hT (U.1 i.castSucc) s)))
      (P i.succ (freq • U.1 i.succ t)) (Icc 0 T) t :=
    (P i.succ).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) h
  rw [map_smul] at hh
  have eq : (fun s => L' i (traceExtension hT ((⟨P i.castSucc,(P i.castSucc).continuous⟩ : C(H i.castSucc,K i.castSucc)).comp (U.1 i.castSucc)) s)) =
      (fun s => P i.succ (L i (traceExtension hT (U.1 i.castSucc) s))) := by
    funext s
    exact hP i (traceExtension hT (U.1 i.castSucc) s)
  rw [eq]
  exact hh

end ChaplyginBlowup.TimeSobolev
