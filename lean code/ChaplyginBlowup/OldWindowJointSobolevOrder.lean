import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm

/-! The order comparison on each time slice preserves the norm of the
sum of the two physical Sobolev norms on the same old window. -/

noncomputable section
open Set Finset
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem spatialSobolevTraceSize_apply_le {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : List Space → Trace T (HilbertSpatialL2 E)) {m q : ℕ} (hm : m ≤ q)
    (t : Icc (0:ℝ) T) : spatialSobolevTraceSize F m t ≤ spatialSobolevTraceSize F q t := by
  let S (k : ℕ) := ∑ I : Fin k → Fin 3, ‖F ((List.ofFn I).map axis) t‖^2
  have hS (k : ℕ) : 0 ≤ S k := sum_nonneg fun _ _ => sq_nonneg _
  change Real.sqrt (∑ k ∈ range (m+1), (m.choose k:ℝ)*S k) ≤
    Real.sqrt (∑ k ∈ range (q+1), (q.choose k:ℝ)*S k)
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ k ∈ range (m+1), (q.choose k:ℝ)*S k := sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k hm) (hS k)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hm))
      (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (hS k))

theorem norm_joint_spatialSobolevTraceSize_monotone {T : ℝ}
    (V : List Space → Trace T (HilbertSpatialL2 Space))
    (C : List Space → Trace T (HilbertSpatialL2 ℝ)) :
    Monotone (fun m => ‖spatialSobolevTraceSize V m+spatialSobolevTraceSize C m‖) := by
  intro m q hm
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  have v₀ : 0 ≤ spatialSobolevTraceSize V m t := Real.sqrt_nonneg _
  have c₀ : 0 ≤ spatialSobolevTraceSize C m t := Real.sqrt_nonneg _
  change ‖spatialSobolevTraceSize V m t+spatialSobolevTraceSize C m t‖ ≤ _
  rw [Real.norm_of_nonneg (add_nonneg v₀ c₀)]
  refine (add_le_add (spatialSobolevTraceSize_apply_le V hm t)
    (spatialSobolevTraceSize_apply_le C hm t)).trans ?_
  exact (Real.le_norm_self _).trans
    ((spatialSobolevTraceSize V q+spatialSobolevTraceSize C q).norm_coe_le_norm t)

end ChaplyginBlowup.Acoustic
