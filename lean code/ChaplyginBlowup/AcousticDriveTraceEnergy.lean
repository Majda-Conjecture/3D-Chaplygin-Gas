import ChaplyginBlowup.AcousticDriveLinearTrace
import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.SlabOrdinaryL2

/-! Ordinary forcing bounds give uniqueness and a continuous trace operator
on the physical scalar and vector space-time L² forcing space. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 9800000 in
theorem exists_acousticDrive_trace_of_ordinary_estimate {T : ℝ} (hT : 0 < T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hρ₀ : ∀ t, 0 < (c (t,0))⁻¹)
    (hρ : ∀ t, AEMeasurable (fun x => (c (t,x))⁻¹) volume)
    (hDensity : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    {K A B : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
    let a (z : SpaceTime) := (c z^2)⁻¹
    let F := JointL2 AcousticFibre τ (volume : Measure Space)
    let s (f : F) (z : SpaceTime) := (f z).fst
    let V (f : F) (z : SpaceTime) := (f z).snd
    AEStronglyMeasurable a σ →
    (∀ᵐ z ∂σ, ‖a z‖ ≤ K) →
    (∀ f : F, Nonempty (AcousticDriveSolution T hT c v (s f) (V f))) →
    (∀ (f : SpaceTime → ℝ) (g : SpaceTime → Space),
      AEStronglyMeasurable f σ → MemLp g 2 σ →
      ∀ Z : AcousticDriveSolution T hT c v f g,
      (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t) + localEnergy τ Z.state.size ≤
        ENNReal.ofReal A*(ordinaryNorm τ (fun z => a z*f z)+
          ENNReal.ofReal B*ordinaryNorm τ g)) →
    ∃ L : F →L[ℝ] Trace T EnergySpace, ‖L‖ ≤ A*(K+B)*Real.sqrt T ∧
      (∀ f, ∃ Z : AcousticDriveSolution T hT c v (s f) (V f), Z.energyTrace = L f) ∧
      ∀ (f : F) (Z : AcousticDriveSolution T hT c v (s f) (V f)), Z.energyTrace = L f := by
  intro τ σ a F s V ha hKa hSolve hOrd
  let D := A*(K+B)*Real.sqrt T
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hA (add_nonneg hK hB)) (Real.sqrt_nonneg T)
  apply exists_acousticDrive_linearTrace hT hρ₀ hρ hDensity hD hSolve
  · intro Z
    have h := hOrd 0 0 aestronglyMeasurable_zero (MemLp.zero : MemLp (0 : SpaceTime → Space) 2 σ) Z
    have h0 : (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t) ≤ ENNReal.ofReal 0 := by
      have h' := (le_add_right le_rfl).trans h
      simpa [ordinaryNorm] using h'
    exact norm_eq_zero.mp (le_antisymm
      (kineticTrace_norm_le_of_slice_bound Z.state Z.energyTrace (le_refl 0) Z.trace_rep h0)
      (norm_nonneg _))
  · intro f Z
    have hsf : AEStronglyMeasurable (s f) σ :=
      (WithLp.fstL 2 ℝ ℝ Space).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
    have hVf : AEStronglyMeasurable (V f) σ :=
      (WithLp.sndL 2 ℝ ℝ Space).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
    have hVdom : ∀ᵐ z ∂σ, ‖V f z‖ ≤ ‖f z‖ :=
      Eventually.of_forall fun z => WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (f z)
    have hVlp : MemLp (V f) 2 σ := (Lp.memLp f).of_le hVf hVdom
    have hSfdom : ∀ᵐ z ∂σ, ‖a z*s f z‖ ≤ K*‖f z‖ := hKa.mono fun z hz => by
      rw [norm_mul]
      exact mul_le_mul hz
        (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) (f z)) (norm_nonneg _) hK
    have hSfLp : MemLp (fun z => a z*s f z) 2 σ :=
      (Lp.memLp f).of_le_mul (ha.mul hsf) hSfdom
    have hSNorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hSfdom 2
    have hVNorm : eLpNorm (V f) 2 σ ≤ eLpNorm (f : SpaceTime → AcousticFibre) 2 σ :=
      eLpNorm_mono_ae hVdom
    have hTime : (τ univ)^((2:ℝ)⁻¹) = ENNReal.ofReal (Real.sqrt T) := by
      rw [show τ univ = ENNReal.ofReal T by simp [τ,timeMeasure,Real.volume_Ioc],
        show ((2:ℝ)⁻¹) = 1 / 2 by norm_num, Real.sqrt_eq_rpow,
        ENNReal.ofReal_rpow_of_nonneg hT.le (by norm_num : 0 ≤ (1:ℝ) / 2)]
    have hR := hOrd (s f) (V f) hsf hVlp Z
    have hSize : (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t) ≤
        ENNReal.ofReal D*ENNReal.ofReal ‖f‖ := calc
      _ ≤ _ := (le_add_right le_rfl).trans hR
      _ ≤ ENNReal.ofReal A*
          ((ENNReal.ofReal K*eLpNorm (f : SpaceTime → AcousticFibre) 2 σ)*ENNReal.ofReal (Real.sqrt T)+
            ENNReal.ofReal B*(eLpNorm (f : SpaceTime → AcousticFibre) 2 σ*ENNReal.ofReal (Real.sqrt T))) := by
        rw [← hTime]
        exact mul_le_mul' le_rfl (add_le_add
          ((ordinaryNorm_le_spacetimeL2 hSfLp).trans (mul_le_mul' hSNorm le_rfl))
          (mul_le_mul' le_rfl
            ((ordinaryNorm_le_spacetimeL2 hVlp).trans (mul_le_mul' hVNorm le_rfl))))
      _ = _ := by
        have hD' : ENNReal.ofReal D = ENNReal.ofReal A *
            (ENNReal.ofReal K + ENNReal.ofReal B) * ENNReal.ofReal (Real.sqrt T) := by
          dsimp only [D]
          rw [ENNReal.ofReal_mul (mul_nonneg hA (add_nonneg hK hB)),
            ENNReal.ofReal_mul hA, ENNReal.ofReal_add hK hB]
        rw [hD', ← Lp.enorm_def, ← ofReal_norm]
        ring
    apply kineticTrace_norm_le_of_slice_bound Z.state Z.energyTrace
      (mul_nonneg hD (norm_nonneg _)) Z.trace_rep
    rwa [ENNReal.ofReal_mul hD]

end ChaplyginBlowup.Acoustic
