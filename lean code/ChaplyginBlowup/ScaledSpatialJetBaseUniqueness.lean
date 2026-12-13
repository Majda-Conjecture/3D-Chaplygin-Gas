import ChaplyginBlowup.ScaledSpatialJetGraph

/-! The physical value determines all normalized spatial and temporal
coordinates of the closed graph. The source and correction can therefore
be identified by their actual time slices. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

namespace Sobolev

set_option maxHeartbeats 2400000 in
theorem scaledSpatialJetGraph_eq_of_base {freq : ℝ} (hf : 0 < freq) (m : ℕ)
    (U V : scaledSpatialJetGraph (K := K) freq m)
    (h : spatialJetRead freq m ⟨0,Fin.elim0⟩ U.1 = spatialJetRead freq m ⟨0,Fin.elim0⟩ V.1) :
    U = V := by
  have hAll (k : ℕ) (hk : k ≤ m) (J : Fin k → Fin 3) :
      spatialJetRead freq m ⟨⟨k,Nat.lt_succ_of_le hk⟩,J⟩ U.1 =
        spatialJetRead freq m ⟨⟨k,Nat.lt_succ_of_le hk⟩,J⟩ V.1 := by
    induction k with
    | zero =>
      have hJ : J = Fin.elim0 := funext fun i => Fin.elim0 i
      subst J
      exact h
    | succ k ih =>
      have hLess : k < m := Nat.lt_of_succ_le hk
      let w : SpatialJetIndex m := ⟨⟨k,Nat.lt_succ_of_le hLess.le⟩,Fin.tail J⟩
      have hU := U.2 w hLess (J 0)
      have hV := V.2 w hLess (J 0)
      have hWord : spatialJetRead freq m w U.1 = spatialJetRead freq m w V.1 :=
        ih (by omega) (Fin.tail J)
      rw [hWord] at hU
      have hEq := hU.unique hV
      simpa only [spatialJetIndexCons,w,Fin.cons_self_tail] using hEq
  apply Subtype.ext
  apply PiLp.ext
  intro w
  have h := hAll w.1.val (Nat.le_of_lt_succ w.1.isLt) w.2
  change (spatialJetNormFactor freq m w)⁻¹ • (U.1.ofLp w) =
    (spatialJetNormFactor freq m w)⁻¹ • (V.1.ofLp w) at h
  have hh := congrArg (fun x : HilbertSpatialL2 K => spatialJetNormFactor freq m w • x) h
  simpa only [smul_smul,mul_inv_cancel₀ (spatialJetNormFactor_pos hf m w).ne',one_smul] using hh

end Sobolev

end ChaplyginBlowup
