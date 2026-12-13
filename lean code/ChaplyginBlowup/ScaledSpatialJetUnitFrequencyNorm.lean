import ChaplyginBlowup.ScaledSpatialJetTrace
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm

/-! At unit frequency the complete graph reads the exact spatial norm
already estimated by the original weighted right inverse. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

set_option maxHeartbeats 10500000 in
theorem norm_scaledSpatialJetTraceOfWeakWords_one {T : ℝ} {m : ℕ}
    (U : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun w => U w t)) :
    ‖scaledSpatialJetTraceOfWeakWords (show 0 < (1:ℝ) from zero_lt_one) U hU‖ =
      angularFourierFactor*‖spatialSobolevTraceSize U m‖ := by
  let A := scaledSpatialJetTraceOfWeakWords (show 0 < (1:ℝ) from zero_lt_one) U hU
  let B := angularFourierFactor • spatialSobolevTraceSize U m
  let E (t : Icc (0:ℝ) T) :=
    ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
      ∑ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis) t‖^2
  have hE (t : Icc (0:ℝ) T) : 0 ≤ E t :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hPt (t : Icc (0:ℝ) T) : ‖A t‖ = ‖B t‖ := by
    have hB : ‖B t‖ = angularFourierFactor*Real.sqrt (E t) := by
      change |angularFourierFactor*Real.sqrt (E t)| = _
      rw [abs_of_nonneg (mul_nonneg angularFourierFactor_pos.le (Real.sqrt_nonneg _))]
    rw [hB]
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg angularFourierFactor_pos.le (Real.sqrt_nonneg _))).mp
    rw [norm_sq_scaledSpatialJetTraceOfWeakWords,mul_pow,Real.sq_sqrt (hE t)]
    simp only [inv_one,one_pow,mul_one,Fintype.sum_sigma,E]
    simp_rw [Finset.mul_sum,mul_assoc]
    let p (k : ℕ) := ∑ I : Fin k → Fin 3,
      angularFourierFactor^2*((m.choose k:ℝ)*‖U ((List.ofFn I).map axis) t‖^2)
    change (∑ k : Fin (m+1), p k.val) = ∑ k ∈ Finset.range (m+1), p k
    rw [Fin.sum_univ_eq_sum_range]
  have hAB : ‖A‖ = ‖B‖ := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le A (norm_nonneg B)).mpr fun t => (hPt t).le.trans (B.norm_coe_le_norm t)
    · exact (ContinuousMap.norm_le B (norm_nonneg A)).mpr fun t => (hPt t).ge.trans (A.norm_coe_le_norm t)
  change ‖A‖ = _
  rw [hAB]
  simp only [B,norm_smul,Real.norm_of_nonneg angularFourierFactor_pos.le]

end ChaplyginBlowup.Sobolev
