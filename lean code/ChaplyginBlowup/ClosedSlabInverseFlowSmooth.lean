import ChaplyginBlowup.ClosedSlabActualFlowGeometry

/-! Recover smoothness of the actual inverse particle map by differentiating
the same inverse identities on the closed physical slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12000000 in
theorem closedSlab_inverseFlow_contDiffOn_of_smooth_forward {T : ℝ} (hT : 0 < T)
    (Φ : ℝ → Space ≃ₜ Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ 1 Y S → ContDiffOn ℝ ∞ Y S := by
  intro S X Y hX hY
  let F (z : SpaceTime) := (z.1,X z)
  let G (z : SpaceTime) := (z.1,Y z)
  let DF := fderivWithin ℝ F S
  let DG := fderivWithin ℝ G S
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hF : ContDiffOn ℝ ∞ F S := contDiffOn_fst.prodMk hX
  have hG : ContDiffOn ℝ 1 G S := contDiffOn_fst.prodMk hY
  have hFS : MapsTo F S S := fun z hz => ⟨hz.1,mem_univ _⟩
  have hGS : MapsTo G S S := fun z hz => ⟨hz.1,mem_univ _⟩
  have hFG : EqOn (F ∘ G) id S := by
    rintro ⟨t,x⟩ _
    exact Prod.ext rfl ((Φ t).apply_symm_apply x)
  have hGF : EqOn (G ∘ F) id S := by
    rintro ⟨t,x⟩ _
    exact Prod.ext rfl ((Φ t).symm_apply_apply x)
  have hFd := hF.differentiableOn (by simp)
  have hGd := hG.differentiableOn (by simp)
  have hInverse (z : SpaceTime) (hz : z ∈ S) :
      IsUnit (DF (G z)) ∧ DG z = Ring.inverse (DF (G z)) := by
    have hAtF : HasFDerivWithinAt F (DF (G z)) S (G z) := (hFd _ (hGS hz)).hasFDerivWithinAt
    have hAtG : HasFDerivWithinAt G (DG z) S z := (hGd _ hz).hasFDerivWithinAt
    have hA : DF (G z)*DG z = 1 := by
      have hComp : HasFDerivWithinAt (F ∘ G) (DF (G z)*DG z) S z := hAtF.comp z hAtG hGS
      have h := (HasFDerivWithinAt.congr' hComp hFG.symm hz).fderivWithin (hS z hz)
      have hi := ((hasFDerivAt_id z).hasFDerivWithinAt (s := S)).fderivWithin (hS z hz)
      exact h.symm.trans hi
    have hB : DG z*DF (G z) = 1 := by
      have hAtG' : HasFDerivWithinAt G (DG z) S (F (G z)) := by
        rw [show F (G z) = z from hFG hz]
        exact hAtG
      have hComp : HasFDerivWithinAt (G ∘ F) (DG z*DF (G z)) S (G z) := hAtG'.comp (G z) hAtF hFS
      have h := (HasFDerivWithinAt.congr' hComp hGF.symm (hGS hz)).fderivWithin (hS _ (hGS hz))
      have hi := ((hasFDerivAt_id (G z)).hasFDerivWithinAt (s := S)).fderivWithin (hS _ (hGS hz))
      exact h.symm.trans hi
    have hU : IsUnit (DF (G z)) := ⟨⟨DF (G z),DG z,hA,hB⟩,rfl⟩
    refine ⟨hU,?_⟩
    calc
      _ = (Ring.inverse (DF (G z))*DF (G z))*DG z := by rw [Ring.inverse_mul_cancel _ hU,one_mul]
      _ = _ := by rw [mul_assoc,hA,mul_one]
  have hFs : ContDiffOn ℝ ∞ DF S := hF.fderivWithin hS (m := ∞) (by simp)
  have hAll : ContDiffOn ℝ ∞ G S := by
    apply contDiffOn_infty.mpr
    intro m
    induction m with
    | zero => exact contDiffOn_zero.mpr hG.continuousOn
    | succ m ih =>
      rw [Nat.cast_succ]
      refine (contDiffOn_succ_iff_fderivWithin hS).mpr ⟨hGd,by simp,?_⟩
      have hc : ContDiffOn ℝ m (DF ∘ G) S :=
        (hFs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).comp ih hGS
      have hR : ContDiffOn ℝ m (Ring.inverse ∘ DF ∘ G) S := by
        intro z hz
        obtain ⟨u,hu⟩ := (hInverse z hz).1
        have hU : ContDiffAt ℝ m Ring.inverse (DF (G z)) := by
          rw [← hu]
          exact contDiffAt_ringInverse ℝ u
        exact hU.comp_contDiffWithinAt z (hc z hz)
      exact hR.congr (fun z hz => (hInverse z hz).2)
  exact contDiff_snd.comp_contDiffOn hAll

end ChaplyginBlowup.Acoustic
