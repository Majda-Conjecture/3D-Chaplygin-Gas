import ChaplyginBlowup.WeakFourierRealTrace
import ChaplyginBlowup.HarmonicScaling

/-! The continuous-in-time integer Sobolev norm on the physical
velocity, with exact Euclidean summation of its Fourier coordinates. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap Finset

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def traceSobolevEnergy {T : ℝ} (U : List Space → Trace T (HilbertSpatialL2 E))
    (m : ℕ) (t : Icc (0:ℝ) T) : ℝ :=
  ∑ k ∈ range (m+1), (m.choose k:ℝ)*
    ∑ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis) t‖^2

private theorem traceSobolevEnergy_nonneg {T : ℝ}
    (U : List Space → Trace T (HilbertSpatialL2 E)) (m : ℕ) (t : Icc (0:ℝ) T) :
    0 ≤ traceSobolevEnergy U m t :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

def spatialSobolevTraceSize {T : ℝ} (U : List Space → Trace T (HilbertSpatialL2 E))
    (m : ℕ) : Trace T ℝ :=
  ⟨fun t => Real.sqrt (traceSobolevEnergy U m t),Real.continuous_sqrt.comp
    (continuous_finsetSum _ (fun _ _ => continuous_const.mul
      (continuous_finsetSum _ fun I _ => ((U ((List.ofFn I).map axis)).continuous.norm).pow 2)))⟩

theorem norm_coordinate_traceWord_le_sobolevTraceSize {T : ℝ}
    (U : List Space → Trace T (HilbertSpatialL2 E)) {k m : ℕ} (hk : k ≤ m)
    (I : Fin k → Fin 3) :
    ‖U ((List.ofFn I).map axis)‖ ≤ ‖spatialSobolevTraceSize U m‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  let a (j : ℕ) := ∑ J : Fin j → Fin 3, ‖U ((List.ofFn J).map axis) t‖^2
  have hA (j : ℕ) : 0 ≤ a j := sum_nonneg fun _ _ => sq_nonneg _
  have hC : (1:ℝ) ≤ m.choose k := by exact_mod_cast Nat.choose_pos hk
  have hTerm : ‖U ((List.ofFn I).map axis) t‖^2 ≤ traceSobolevEnergy U m t := calc
    _ ≤ a k := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ I)
    _ ≤ (m.choose k:ℝ)*a k := le_mul_of_one_le_left (hA k) hC
    _ ≤ _ := single_le_sum (f := fun j => (m.choose j:ℝ)*a j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hA j)) (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hNorm : ‖U ((List.ofFn I).map axis) t‖ ≤ spatialSobolevTraceSize U m t := by
    change ‖U ((List.ofFn I).map axis) t‖ ≤ Real.sqrt (traceSobolevEnergy U m t)
    exact (Real.le_sqrt (norm_nonneg _) (traceSobolevEnergy_nonneg U m t)).mpr hTerm
  exact hNorm.trans ((Real.le_norm_self _).trans ((spatialSobolevTraceSize U m).norm_coe_le_norm t))

theorem spatialSobolevTraceSize_le_of_wordBounds {T M : ℝ} (m : ℕ)
    (U : List Space → Trace T (HilbertSpatialL2 E)) (hM : 0 ≤ M)
    (hU : ∀ k ≤ m, ∀ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis)‖ ≤ M) :
    ‖spatialSobolevTraceSize U m‖ ≤ (2:ℝ)^m*M := by
  have hBound : 0 ≤ (2:ℝ)^m*M := by positivity
  apply (ContinuousMap.norm_le _ hBound).mpr
  intro t
  change |Real.sqrt (traceSobolevEnergy U m t)| ≤ (2:ℝ)^m*M
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_le_left hBound).mpr
  have hCount (k : ℕ) (hk : k ≤ m) :
      (∑ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis) t‖^2) ≤ (3:ℝ)^k*M^2 := calc
    _ ≤ ∑ _I : Fin k → Fin 3, M^2 := sum_le_sum fun I _ =>
      pow_le_pow_left₀ (norm_nonneg _) (((U ((List.ofFn I).map axis)).norm_coe_le_norm t).trans
        (hU k hk I)) 2
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat]
  have hBinom : (∑ k ∈ range (m+1), (m.choose k:ℝ)*(3:ℝ)^k) = (4:ℝ)^m := by
    simpa only [show (3:ℝ)+1 = 4 by norm_num,one_pow,mul_one,one_mul,mul_comm] using
      (add_pow (3:ℝ) 1 m).symm
  calc
    traceSobolevEnergy U m t ≤ ∑ k ∈ range (m+1), (m.choose k:ℝ)*((3:ℝ)^k*M^2) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (hCount k (Nat.lt_succ_iff.mp (mem_range.mp hk))) (Nat.cast_nonneg _)
    _ = (4:ℝ)^m*M^2 := by simp only [← mul_assoc,← sum_mul,hBinom]
    _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm m 2,pow_mul] <;> norm_num

private def vectorComplexCoordinate (i : Fin 3) : Space →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)

private theorem vectorLp_sum_coordinate_norm_sq (u : SpatialL2) :
    ∑ i : Fin 3, ‖(vectorComplexCoordinate i).compLpL 2 (volume : Measure Space) u‖^2 = ‖u‖^2 := by
  have hu : MemLp (u : Space → Space) 2 (volume : Measure Space) := Lp.memLp _
  have h (i : Fin 3) : ‖(vectorComplexCoordinate i).compLpL 2 (volume : Measure Space) u‖ =
      lpNorm (fun x => u x i) 2 volume := by
    let P := vectorComplexCoordinate i
    have hMem := LocalHarmonic.scalar_component_memLp (u : Space → Space) hu i
    rw [Lp.norm_def,← toReal_eLpNorm hMem.1]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae
    filter_upwards [P.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) u] with x hx
    change ‖(P.compLpL 2 (volume : Measure Space) u) x‖ = _
    rw [hx]
    exact Complex.norm_real _
  simp_rw [h]
  rw [LocalHarmonic.sum_component_energy (u : Space → Space) hu,Lp.norm_def,toReal_eLpNorm hu.1]

set_option maxHeartbeats 16000000 in
theorem exists_spatialSobolevTraceSize_fourier {T : ℝ} (m : ℕ)
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ t : Icc (0:ℝ) T, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    let A (i : Fin 3) :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)).compLpL 2 (volume : Measure Space)
    ∃ G : Fin 3 → Trace T Sobolev.SpatialL2,
      (∀ i t, Sobolev.IsWeightedTransform m (A i (U [] t)) (G i t)) ∧
      ∀ t, spatialSobolevTraceSize U m t = Real.sqrt (∑ i, ‖G i t‖^2) := by
  intro A
  let V (i : Fin 3) (l : List Space) := (A i).compLeftContinuous ℝ (Icc (0:ℝ) T) (U l)
  have hV (i : Fin 3) (t : Icc (0:ℝ) T) :
      HasSpatialWeakDerivativesTo m (fun l => V i l t) :=
    fun l e hl => (hU t l e hl).compLpL (vectorComplexCoordinate i)
  choose G hG using fun i => Sobolev.exists_weightedTransform_trace_of_weakCoordinateJets m (V i) (hV i)
  refine ⟨G,fun i t => (hG i t).1,?_⟩
  intro t
  apply congrArg Real.sqrt
  change traceSobolevEnergy U m t = ∑ i, ‖G i t‖^2
  have hWeight (i : Fin 3) :
      ‖G i t‖^2 = ∑ k ∈ range (m+1), (m.choose k:ℝ)*
        ∑ I : Fin k → Fin 3, ‖V i ((List.ofFn I).map axis) t‖^2 := by
    simpa only [List.map_ofFn,Function.comp_def] using (hG i t).2
  have hComponents (l : List Space) : (∑ i, ‖V i l t‖^2) = ‖U l t‖^2 :=
    vectorLp_sum_coordinate_norm_sq (U l t)
  symm
  calc
    (∑ i, ‖G i t‖^2) = ∑ k ∈ range (m+1), (m.choose k:ℝ)*
        ∑ I : Fin k → Fin 3, ∑ i, ‖V i ((List.ofFn I).map axis) t‖^2 := by
      simp_rw [hWeight,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      exact sum_comm
    _ = _ := by simp only [hComponents,traceSobolevEnergy]

end ChaplyginBlowup.Acoustic
