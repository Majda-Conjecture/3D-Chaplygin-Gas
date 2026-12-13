import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.PiolaFixedSobolevBudget
import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.WeightedInverseRecurrence

/-! The physical norm of the weighted inverse at a fixed Sobolev
order. Velocity and the acoustic pair are evaluated at the same time
before taking the supremum. -/

noncomputable section

open Finset Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

def coupledSobolevTraceSize {T : ℝ} (m : ℕ)
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace) : Trace T ℝ :=
  let f := spatialSobolevTraceSize U m
  let g := spatialSobolevTraceSize W m
  ⟨fun t => Real.sqrt ((f t)^2+(g t)^2),
    Real.continuous_sqrt.comp ((f.continuous.pow 2).add (g.continuous.pow 2))⟩

theorem norm_coupledSobolevTraceSize_le {T : ℝ} (m : ℕ)
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace) :
    ‖coupledSobolevTraceSize m U W‖ ≤ ‖spatialSobolevTraceSize U m‖+‖spatialSobolevTraceSize W m‖ := by
  let f := spatialSobolevTraceSize U m
  let g := spatialSobolevTraceSize W m
  apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg f) (norm_nonneg g))).mpr
  intro t
  change ‖Real.sqrt ((f t)^2+(g t)^2)‖ ≤ ‖f‖+‖g‖
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_le_left (add_nonneg (norm_nonneg f) (norm_nonneg g))).mpr
  have hf : (f t)^2 ≤ ‖f‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg (f t)) (f.norm_coe_le_norm t) 2
  have hg : (g t)^2 ≤ ‖g‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg (g t)) (g.norm_coe_le_norm t) 2
  exact (add_le_add hf hg).trans (by nlinarith only [mul_nonneg (norm_nonneg f) (norm_nonneg g)])

theorem norms_le_coupledSobolevTraceSize {T : ℝ} (m : ℕ)
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace) :
    ‖spatialSobolevTraceSize U m‖ ≤ ‖coupledSobolevTraceSize m U W‖ ∧
    ‖spatialSobolevTraceSize W m‖ ≤ ‖coupledSobolevTraceSize m U W‖ := by
  let f := spatialSobolevTraceSize U m
  let g := spatialSobolevTraceSize W m
  let h := coupledSobolevTraceSize m U W
  have hPoint (t : Icc (0:ℝ) T) : ‖f t‖ ≤ h t ∧ ‖g t‖ ≤ h t := by
    change ‖f t‖ ≤ Real.sqrt ((f t)^2+(g t)^2) ∧ ‖g t‖ ≤ Real.sqrt ((f t)^2+(g t)^2)
    have hSum := add_nonneg (sq_nonneg (f t)) (sq_nonneg (g t))
    constructor
    · apply (Real.le_sqrt (norm_nonneg _) hSum).mpr
      simpa only [Real.norm_eq_abs,sq_abs] using le_add_of_nonneg_right (sq_nonneg (g t))
    · apply (Real.le_sqrt (norm_nonneg _) hSum).mpr
      simpa only [Real.norm_eq_abs,sq_abs] using le_add_of_nonneg_left (sq_nonneg (f t))
  have hBound (t : Icc (0:ℝ) T) : h t ≤ ‖h‖ :=
    (Real.le_norm_self _).trans (h.norm_coe_le_norm t)
  exact ⟨(ContinuousMap.norm_le _ (norm_nonneg h)).mpr fun t => (hPoint t).1.trans (hBound t),
    (ContinuousMap.norm_le _ (norm_nonneg h)).mpr fun t => (hPoint t).2.trans (hBound t)⟩

def weightedInversePhysicalSobolevNorm {T : ℝ} (m : ℕ) (integratedResidualSize : ℝ)
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (rate displacement : List Space → spaceFirstL2 T) : ℝ :=
  ‖coupledSobolevTraceSize m U W‖+labelTimeSobolevNorm rate m+
    (Real.pi/T*Real.exp (-integratedResidualSize/2))*labelTimeSobolevNorm displacement m

theorem jacobi_displacement_prefactor_eq_inv {T : ℝ} (hT : 0 < T) (r : ℝ) :
    ((T/Real.pi)*Real.exp (r/2))⁻¹ = (Real.pi/T)*Real.exp (-r/2) := by
  rw [show -r/2 = -(r/2) by ring,Real.exp_neg]
  field_simp [hT.ne',Real.pi_pos.ne',(Real.exp_pos (r/2)).ne']

theorem weightedInversePhysicalSobolevNorm_nonneg {T r : ℝ} (hT : 0 ≤ T) (m : ℕ)
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (rate displacement : List Space → spaceFirstL2 T) :
    0 ≤ weightedInversePhysicalSobolevNorm m r U W rate displacement :=
  add_nonneg (add_nonneg (norm_nonneg _) (labelTimeSobolevNorm_nonneg _ _))
    (mul_nonneg (mul_nonneg (div_nonneg Real.pi_pos.le hT) (Real.exp_pos _).le)
      (labelTimeSobolevNorm_nonneg _ _))

theorem weightedInversePhysicalSobolevNorm_zero_le {T r : ℝ} (hT : 0 ≤ T)
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (rate displacement : List Space → spaceFirstL2 T) :
    weightedInversePhysicalSobolevNorm 0 r U W rate displacement ≤
      ‖U []‖+‖W []‖+‖rate []‖+(Real.pi/T*Real.exp (-r/2))*‖displacement []‖ := by
  have hNil (I : Fin 0 → Fin 3) : (List.ofFn I).map axis = [] :=
    List.eq_nil_of_length_eq_zero (by simp only [List.length_map,List.length_ofFn])
  have hTrace {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (A : List Space → Trace T (HilbertSpatialL2 E)) :
      ‖spatialSobolevTraceSize A 0‖ ≤ ‖A []‖ := by
    have h := spatialSobolevTraceSize_le_of_wordBounds 0 A (norm_nonneg (A [])) (by
      intro k hk I
      obtain rfl := Nat.eq_zero_of_le_zero hk
      rw [hNil I])
    simpa only [pow_zero,one_mul] using h
  have hTime (A : List Space → spaceFirstL2 T) : labelTimeSobolevNorm A 0 ≤ ‖A []‖ := by
    have h := labelTimeSobolevNorm_le_of_wordMaximum A 0 (norm_nonneg (A [])) (by
      intro k hk
      obtain rfl := Nat.eq_zero_of_le_zero hk
      apply Finset.sup'_le
      intro I _
      rw [hNil I])
    simpa only [pow_zero,one_mul] using h
  exact add_le_add (add_le_add
    ((norm_coupledSobolevTraceSize_le 0 U W).trans (add_le_add (hTrace U) (hTrace W))) (hTime rate))
    (mul_le_mul_of_nonneg_left (hTime displacement)
      (mul_nonneg (div_nonneg Real.pi_pos.le hT) (Real.exp_pos _).le))

/-- The physical L²-in-time Sobolev norm of the pair of weighted sources.
The scalar component is the mass source and the vector component is
the momentum source. -/
def weightedInverseSourceSobolevNorm {T : ℝ}
    (F : List Space → TimeL2 T EnergySpace) (m : ℕ) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
    ∑ I : Fin k → Fin 3, ‖F ((List.ofFn I).map axis)‖^2)

theorem weightedInverseSourceSobolevNorm_nonneg {T : ℝ}
    (F : List Space → TimeL2 T EnergySpace) (m : ℕ) :
    0 ≤ weightedInverseSourceSobolevNorm F m := Real.sqrt_nonneg _

theorem norm_coordinateWord_le_weightedInverseSourceSobolevNorm {T : ℝ} {k m : ℕ}
    (F : List Space → TimeL2 T EnergySpace) (hk : k ≤ m) (I : Fin k → Fin 3) :
    ‖F ((List.ofFn I).map axis)‖ ≤ weightedInverseSourceSobolevNorm F m := by
  apply (sq_le_sq₀ (norm_nonneg _) (weightedInverseSourceSobolevNorm_nonneg _ _)).mp
  unfold weightedInverseSourceSobolevNorm
  let S (j : ℕ) := ∑ J : Fin j → Fin 3, ‖F ((List.ofFn J).map axis)‖^2
  have hS (j : ℕ) : 0 ≤ S j := sum_nonneg fun _ _ => sq_nonneg _
  change ‖F ((List.ofFn I).map axis)‖^2 ≤
    (Real.sqrt (∑ j ∈ range (m+1), (m.choose j:ℝ)*S j))^2
  rw [Real.sq_sqrt (sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hS j))]
  have hChoose : (1:ℝ) ≤ m.choose k := by exact_mod_cast Nat.choose_pos hk
  calc
    _ ≤ S k := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ I)
    _ ≤ (m.choose k:ℝ)*S k := le_mul_of_one_le_left (hS k) hChoose
    _ ≤ _ := single_le_sum (f := fun j => (m.choose j:ℝ)*S j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hS j)) (mem_range.mpr (Nat.lt_succ_of_le hk))

private theorem sobolevExpansion_le {b m : ℕ} (hbm : b ≤ m) (S : ℕ → ℝ)
    (hS : ∀ k, 0 ≤ S k) :
    (∑ k ∈ range (b+1), (b.choose k:ℝ)*S k) ≤ ∑ k ∈ range (m+1), (m.choose k:ℝ)*S k := by
  calc
    _ ≤ ∑ k ∈ range (b+1), (m.choose k:ℝ)*S k := sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k hbm) (hS k)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hbm))
      (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (hS k))

theorem weightedInverseSourceSobolevNorm_monotone {T : ℝ}
    (F : List Space → TimeL2 T EnergySpace) : Monotone (weightedInverseSourceSobolevNorm F) := by
  intro b m hbm
  unfold weightedInverseSourceSobolevNorm
  exact Real.sqrt_le_sqrt (sobolevExpansion_le hbm
    (fun k => ∑ I : Fin k → Fin 3, ‖F ((List.ofFn I).map axis)‖^2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _))

theorem norm_spatialSobolevTraceSize_monotone {T : ℝ} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : List Space → Trace T (HilbertSpatialL2 E)) :
    Monotone (fun m => ‖spatialSobolevTraceSize F m‖) := by
  intro b m hbm
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  let S (k : ℕ) := ∑ I : Fin k → Fin 3, ‖F ((List.ofFn I).map axis) t‖^2
  change ‖Real.sqrt (∑ k ∈ range (b+1), (b.choose k:ℝ)*S k)‖ ≤ ‖spatialSobolevTraceSize F m‖
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hLe := Real.sqrt_le_sqrt (sobolevExpansion_le hbm S
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact hLe.trans ((Real.le_norm_self _).trans ((spatialSobolevTraceSize F m).norm_coe_le_norm t))

/-- The background norm at unit spatial scale, with the derivative
orders of the velocity, density residual and momentum residual. -/
def weightedInverseBackgroundSobolevNorm {T : ℝ} (m : ℕ)
    (background : List Space → Trace T EnergySpace)
    (massResidual : List Space → Trace T (HilbertSpatialL2 ℝ))
    (residualGradient : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)) : ℝ :=
  1+‖spatialSobolevTraceSize background (m+2)‖+
    ‖spatialSobolevTraceSize massResidual (m+1)‖+‖spatialSobolevTraceSize residualGradient m‖

theorem weightedInverseBackgroundSobolevNorm_monotone {T : ℝ}
    (background : List Space → Trace T EnergySpace)
    (massResidual : List Space → Trace T (HilbertSpatialL2 ℝ))
    (residualGradient : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)) :
    Monotone (fun m => weightedInverseBackgroundSobolevNorm m background massResidual residualGradient) := by
  intro b m hbm
  exact add_le_add (add_le_add (add_le_add le_rfl
    (norm_spatialSobolevTraceSize_monotone background (Nat.add_le_add_right hbm 2)))
    (norm_spatialSobolevTraceSize_monotone massResidual (Nat.add_le_add_right hbm 1)))
    (norm_spatialSobolevTraceSize_monotone residualGradient hbm)

/-- Assemble the four estimates in the order used in (3.74). The
pressure term is the pressure entering the previous-order source. -/
theorem weightedInversePhysicalSobolevNorm_recursion_of_component_bounds
    {T P pressure source : ℝ} (hT : 0 < T) (hP : 2 ≤ P)
    (j b a : ℕ) (F : List Space → TimeL2 T EnergySpace)
    (background : List Space → Trace T EnergySpace)
    (γ : SpaceTime → ℝ) (massResidual : List Space → Trace T (HilbertSpatialL2 ℝ))
    (residualGradient : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (rate displacement : List Space → spaceFirstL2 T) :
    let r := ∫ t, lpNorm (fun x => γ (t,x)) ∞ (volume : Measure Space) ∂timeMeasure T
    let B := weightedInverseBackgroundSobolevNorm j background massResidual residualGradient
    let U₀ := weightedInversePhysicalSobolevNorm (j-1) r U W rate displacement
    let D := weightedInverseSourceSobolevNorm F j+U₀+B*weightedInverseSourceSobolevNorm F b
    let C := P^(a*(j+1))*Real.exp ((a:ℝ)*((j:ℝ)+1)^4)
    let V := ‖spatialSobolevTraceSize U j‖+labelTimeSobolevNorm rate j+
      (Real.pi/T*Real.exp (-r/2))*labelTimeSobolevNorm displacement j
    pressure ≤ C*D → source ≤ C*(D+pressure) → V ≤ C*(D+source) →
    ‖spatialSobolevTraceSize W j‖ ≤ C*(D+V+pressure) →
    weightedInversePhysicalSobolevNorm j r U W rate displacement ≤
      P^((4*a+3)*(j+1))*Real.exp (((4*a+3:ℕ):ℝ)*((j:ℝ)+1)^4)*D := by
  intro r B U₀ D C V hPressure hSource hVelocity hAcoustic
  have hB : 0 ≤ B := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hD : 0 ≤ D := add_nonneg
    (add_nonneg (weightedInverseSourceSobolevNorm_nonneg F j)
      (weightedInversePhysicalSobolevNorm_nonneg hT.le _ _ _ _ _))
    (mul_nonneg hB (weightedInverseSourceSobolevNorm_nonneg F b))
  have hSize : weightedInversePhysicalSobolevNorm j r U W rate displacement ≤
      V+‖spatialSobolevTraceSize W j‖ := by
    unfold weightedInversePhysicalSobolevNorm
    calc
      _ ≤ (‖spatialSobolevTraceSize U j‖+‖spatialSobolevTraceSize W j‖)+labelTimeSobolevNorm rate j+
          (Real.pi/T*Real.exp (-r/2))*labelTimeSobolevNorm displacement j :=
        add_le_add (add_le_add (norm_coupledSobolevTraceSize_le j U W) le_rfl) le_rfl
      _ = _ := by dsimp only [V]; ring
  exact hSize.trans (weightedInverse_recursion_of_staged_bounds hP j a hD
    hPressure hSource hVelocity hAcoustic)

end ChaplyginBlowup.Acoustic
