import ChaplyginBlowup.ScaledSlabTimeJetCoordinateMap
import ChaplyginBlowup.ScaledSlabPhysicalValueUniqueness

/-! Lowering the spatial order in the manuscript's F and E spaces keeps
the same physical field and all its normalized time derivatives. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem lowerSpatialJetGraph_commute {freq : ℝ} (hf : 0 < freq)
    {a b c d : ℕ} (hab : a ≤ b) (hac : a ≤ c) (hbd : b ≤ d) (hcd : c ≤ d)
    (U : scaledSpatialJetGraph (K := E) freq d) :
    lowerScaledSpatialJetGraph hf hab (lowerScaledSpatialJetGraph hf hbd U) =
      lowerScaledSpatialJetGraph hf hac (lowerScaledSpatialJetGraph hf hcd U) := by
  apply scaledSpatialJetGraph_eq_of_base hf a
  simp only [lowerScaledSpatialJetGraph_read]
  rfl

private def lowerSlabSobolevCoordinate {freq : ℝ} (hf : 0 < freq)
    (q : ℕ) {m n : ℕ} (hmn : m ≤ n) (i : Fin (q+1)) :
    scaledSpatialJetGraph (K := E) freq (n-i.val) →L[ℝ]
      scaledSpatialJetGraph (K := E) freq (m-i.val) :=
  lowerScaledSpatialJetGraph hf (Nat.sub_le_sub_right hmn i.val)

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 5500000 in
theorem exists_lowerScaledSlabSobolevGraph {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    ∃ L : scaledSlabSobolevGraph E hT hf q n →L[ℝ] scaledSlabSobolevGraph E hT hf q m,
      (∀ U, ‖L U‖ ≤ ‖U‖) ∧
      ∀ U t, scaledSlabSobolevValue (K := E) hT hf q m t (L U) =
        scaledSlabSobolevValue (K := E) hT hf q n t U := by
  let H (i : Fin (q+1)) : Type _ := scaledSpatialJetGraph (K := E) freq (n-i.val)
  let K (i : Fin (q+1)) : Type _ := scaledSpatialJetGraph (K := E) freq (m-i.val)
  let Lh : ∀ i : Fin q, H i.castSucc →L[ℝ] H i.succ := slabSobolevSpatialStep E hf n q
  let Lk : ∀ i : Fin q, K i.castSucc →L[ℝ] K i.succ := slabSobolevSpatialStep E hf m q
  let P : ∀ i, H i →L[ℝ] K i := lowerSlabSobolevCoordinate (E := E) hf q hmn
  have hP (i : Fin q) (x : H i.castSucc) : Lk i (P i.castSucc x) = P i.succ (Lh i x) :=
    lowerSpatialJetGraph_commute hf _ _ _ _ x
  let Q (U : scaledSlabSobolevGraph E hT hf q n) : scaledSlabSobolevGraph E hT hf q m :=
    ⟨fun i => (⟨P i,(P i).continuous⟩ : C(H i,K i)).comp (U.1 i),
      map_mem_scaledSlabTimeJetGraph (q := q) (H := H) (K := K) hT Lh Lk P hP U⟩
  have hQ (U : scaledSlabSobolevGraph E hT hf q n) : ‖Q U‖ ≤ ‖U‖ := by
    apply (norm_scaledSlabTimeJetGraph_le_iff (q := q) (H := K) hT freq Lk (Q U) (norm_nonneg U)).mpr
    intro i
    apply (ContinuousMap.norm_le _ (norm_nonneg U)).mpr
    intro t
    have hs : ‖P i (U.1 i t)‖ ≤ ‖U.1 i t‖ :=
      norm_lowerScaledSpatialJetGraph_le hf (Nat.sub_le_sub_right hmn i.val) (U.1 i t)
    exact hs.trans ((U.1 i).norm_coe_le_norm t |>.trans (norm_le_pi_norm U.1 i))
  let L : scaledSlabSobolevGraph E hT hf q n →ₗ[ℝ] scaledSlabSobolevGraph E hT hf q m :=
    { toFun := Q
      map_add' := by
        intro U V
        apply Subtype.ext
        funext i
        apply ContinuousMap.ext
        intro t
        exact map_add (P i) (U.1 i t) (V.1 i t)
      map_smul' := by
        intro r U
        apply Subtype.ext
        funext i
        apply ContinuousMap.ext
        intro t
        exact map_smul (P i) r (U.1 i t) }
  have hL (U : scaledSlabSobolevGraph E hT hf q n) : ‖L U‖ ≤ 1*‖U‖ := by
    rw [one_mul]
    exact hQ U
  refine ⟨L.mkContinuous 1 hL,hQ,?_⟩
  intro U t
  let V : scaledSpatialJetGraph (K := E) freq n := U.1 0 t
  change spatialJetRead freq m ⟨0,Fin.elim0⟩ (lowerScaledSpatialJetGraph hf hmn V).1 =
    spatialJetRead freq n ⟨0,Fin.elim0⟩ V.1
  rw [lowerScaledSpatialJetGraph_read]
  rfl

end ChaplyginBlowup.Acoustic
