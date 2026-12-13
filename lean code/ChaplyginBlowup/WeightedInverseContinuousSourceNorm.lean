import ChaplyginBlowup.WeightedInversePhysicalNorm
import ChaplyginBlowup.AcousticMassRawLeibniz

/-! The spatial right inverse uses the time-L² norm of the same exterior
source whose continuous traces appear in the Newton source norm. -/

noncomputable section

open Set Finset Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 4000000 in
/-- Integration in time of the same spatial Sobolev energy represented
by the continuous trace. -/
theorem weightedInverseSourceSobolevNorm_traceToLp_le {T : ℝ} (hT : 0 ≤ T)
    (U : List Space → Trace T EnergySpace) (n : ℕ) :
    weightedInverseSourceSobolevNorm (fun l => traceToLp hT (U l)) n ≤
      Real.sqrt T*‖spatialSobolevTraceSize U n‖ := by
  let Q := spatialSobolevTraceSize U n
  let W (l : List Space) := traceToLp hT (U l)
  let f (k : ℕ) (i : Fin k → Fin 3) (t : ℝ) :=
    ‖traceExtension hT (U ((List.ofFn i).map axis)) t‖^2
  have hf (k : ℕ) (i : Fin k → Fin 3) : Continuous (f k i) :=
    (((U ((List.ofFn i).map axis)).continuous.comp continuous_projIcc).norm.pow 2)
  have hEnergy (t : ℝ) : ‖traceExtension hT Q t‖^2 =
      ∑ k ∈ range (n+1), (n.choose k:ℝ)*∑ i : Fin k → Fin 3, f k i t := by
    change ‖Real.sqrt (∑ k ∈ range (n+1), (n.choose k:ℝ)*∑ i : Fin k → Fin 3, f k i t)‖^2 = _
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt]
    exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  let F (k : ℕ) (t : ℝ) := (n.choose k:ℝ)*∑ i : Fin k → Fin 3, f k i t
  have hF (k : ℕ) : IntervalIntegrable (F k) volume 0 T :=
    ((continuous_finsetSum univ fun i _ => hf k i).const_mul (n.choose k:ℝ)).intervalIntegrable 0 T
  have hInt : (∫ t in 0..T, ‖traceExtension hT Q t‖^2) =
      ∑ k ∈ range (n+1), (n.choose k:ℝ)*∑ i : Fin k → Fin 3, ∫ t in 0..T, f k i t := calc
    _ = ∫ t in 0..T, ∑ k ∈ range (n+1), F k t :=
      congrArg (fun g : ℝ → ℝ => ∫ t in 0..T, g t) (funext hEnergy)
    _ = ∑ k ∈ range (n+1), ∫ t in 0..T, F k t :=
      intervalIntegral.integral_finsetSum (f := F) (fun k _ => hF k)
    _ = _ := by
      apply sum_congr rfl
      intro k _
      have hInner : (∫ t in 0..T, ∑ i : Fin k → Fin 3, f k i t) =
          ∑ i : Fin k → Fin 3, ∫ t in 0..T, f k i t :=
        intervalIntegral.integral_finsetSum (f := f k) (fun i _ => (hf k i).intervalIntegrable 0 T)
      exact (intervalIntegral.integral_const_mul (n.choose k:ℝ)
        (fun t => ∑ i : Fin k → Fin 3, f k i t)).trans (congrArg ((n.choose k:ℝ) * ·) hInner)
  have hSq : weightedInverseSourceSobolevNorm W n ^ 2 = ‖traceToLp hT Q‖^2 := calc
    _ = ∑ k ∈ range (n+1), (n.choose k:ℝ)*∑ i : Fin k → Fin 3, ‖W ((List.ofFn i).map axis)‖^2 :=
      Real.sq_sqrt (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ => sq_nonneg _))
    _ = ∑ k ∈ range (n+1), (n.choose k:ℝ)*∑ i : Fin k → Fin 3, ∫ t in 0..T, f k i t := by
      apply sum_congr rfl
      intro k _
      apply congrArg ((n.choose k:ℝ) * ·)
      apply sum_congr rfl
      intro i _
      exact timeL2_norm_sq_of_ae hT (traceToLp_ae hT (U ((List.ofFn i).map axis)))
    _ = _ := hInt.symm.trans (timeL2_norm_sq_of_ae hT (traceToLp_ae hT Q)).symm
  apply (sq_le_sq₀ (weightedInverseSourceSobolevNorm_nonneg W n) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg Q))).mp
  change weightedInverseSourceSobolevNorm W n ^ 2 ≤ (Real.sqrt T*‖Q‖)^2
  rw [hSq,timeL2_norm_sq_of_ae hT (traceToLp_ae hT Q),mul_pow,Real.sq_sqrt hT]
  have hIntegrable : IntervalIntegrable (fun t => ‖traceExtension hT Q t‖^2) volume 0 T :=
    ((Q.continuous.comp continuous_projIcc).norm.pow 2).intervalIntegrable 0 T
  calc
    _ ≤ ∫ _ in 0..T, ‖Q‖^2 := intervalIntegral.integral_mono_on hT hIntegrable intervalIntegrable_const
      (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (Q.norm_coe_le_norm (projIcc 0 T hT t)) 2)
    _ = T*‖Q‖^2 := by simp [intervalIntegral.integral_const,smul_eq_mul]

set_option maxHeartbeats 4000000 in
theorem weightedInverseSourceSobolevNorm_le_of_same_trace {T : ℝ}
    (hT : 0 ≤ T) (m : ℕ)
    (src : List Space → TimeL2 T EnergySpace) (F : List Space → Trace T EnergySpace)
    (hsrc : HasTimeL2SpatialWeakDerivativesTo m src)
    (hF : ∀ t, HasSpatialWeakDerivativesTo m (fun l => F l t))
    (h₀ : ∀ᵐ t ∂timeMeasure T, (src [] t : Space → AcousticFibre) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT (F []) t : Space → AcousticFibre)) :
    weightedInverseSourceSobolevNorm src m ≤ Real.sqrt T*‖spatialSobolevTraceSize F m‖ := by
  let G (w : List Space) := traceToLp hT (F w)
  have hG : HasTimeL2SpatialWeakDerivativesTo m G := by
    intro w e hw
    filter_upwards [traceToLp_ae hT (F w),traceToLp_ae hT (F (e::w))] with t ht hte
    change IsSpatialWeakDerivative e (traceToLp hT (F w) t) (traceToLp hT (F (e::w)) t)
    rw [ht,hte]
    exact hF (projIcc 0 T hT t) w e hw
  have hBase : src [] = G [] := by
    apply Lp.ext
    filter_upwards [h₀,traceToLp_ae hT (F [])] with t ht hG₀
    change src [] t = traceToLp hT (F []) t
    rw [hG₀]
    exact Lp.ext ht
  have hEq (w : List Space) (hw : w.length ≤ m) : src w = G w :=
    hsrc.eq_of_base hG hBase w hw hw
  have hNorm : weightedInverseSourceSobolevNorm src m = weightedInverseSourceSobolevNorm G m := by
    unfold weightedInverseSourceSobolevNorm
    apply congrArg Real.sqrt
    apply sum_congr rfl
    intro k hk
    apply congrArg ((m.choose k:ℝ) * ·)
    apply sum_congr rfl
    intro i _
    rw [hEq _ (by simpa only [List.length_map,List.length_ofFn] using Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [hNorm]
  exact weightedInverseSourceSobolevNorm_traceToLp_le hT F m

end ChaplyginBlowup.Acoustic
