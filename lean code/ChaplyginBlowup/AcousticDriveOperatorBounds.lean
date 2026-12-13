import ChaplyginBlowup.AcousticDriveTraceEnergy
import ChaplyginBlowup.AcousticMassDriveOperator

/-! A single acoustic solve supplies the ordinary trace operator and the
local-energy bound of its pure vector response. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 8500000 in
theorem exists_acousticMassDrive_of_combined_energy {T : ℝ} (hT : 0 < T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hρ₀ : ∀ t, 0 < (c (t,0))⁻¹)
    (hρ : ∀ t, AEMeasurable (fun x => (c (t,x))⁻¹) volume)
    (hDensity : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    {C P K cMax : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) (hK : 0 ≤ K) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let a (z : SpaceTime) := (c z^2)⁻¹
    (∀ z, c z ≠ 0) → AEStronglyMeasurable c μ → (∀ᵐ z ∂μ, |c z| ≤ cMax) →
    AEStronglyMeasurable a μ → (∀ᵐ z ∂μ, ‖a z‖ ≤ K) →
    (∀ {f : SpaceTime → ℝ} {J : SpaceTime → Space}, MemLp f 2 μ → MemLp J 2 μ →
      Nonempty (AcousticDriveSolution T hT c v f J)) →
    (∀ {f : SpaceTime → ℝ} {F J : SpaceTime → Space}
      (Z : AcousticDriveSolution T hT c v f (F+J)), AEStronglyMeasurable (fun z => a z*f z) μ →
      MemLp F 2 μ → MemLp J 2 μ →
      (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy τ Z.state.size ≤
        ENNReal.ofReal C*(ordinaryNorm τ (fun z => a z*f z)+
          ENNReal.ofReal P*ordinaryNorm τ F+ENNReal.ofReal P*sourceNorm τ J)) →
    ∃ S : SlabEnergy T →L[ℝ] Trace T EnergySpace,
      ‖S‖ ≤ (C*(K+P)*Real.sqrt T)*(cMax^2+1) ∧
      (∀ g : SlabEnergy T, ∃ Z : AcousticDriveSolution T hT c v
        (fun z => c z^2*(g z).fst) (fun z => (g z).snd), Z.energyTrace = S g) ∧
      (∀ J : SpaceTime → Space, MemLp J 2 μ → ∀ Z : AcousticDriveSolution T hT c v 0 J,
        localEnergy τ Z.state.size ≤ (ENNReal.ofReal C*ENNReal.ofReal P)*sourceNorm τ J) ∧
      ∀ (g : SlabEnergy T) (J : SpaceTime → Space), MemLp J 2 μ →
        ∀ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(g z).fst) (fun z => (g z).snd+J z),
          (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy τ Z.state.size ≤
            ENNReal.ofReal C*((1+ENNReal.ofReal P)*(ENNReal.ofReal T)^(1/2:ℝ)*‖g‖ₑ+
              ENNReal.ofReal P*sourceNorm τ J) := by
  intro τ μ a hne hc hMax ha hA hSolve hEst
  have hOrdinaryZero : ordinaryNorm τ (0 : SpaceTime → Space) = 0 := by simp [ordinaryNorm]
  have hScalarZero : ordinaryNorm τ (fun z => a z*(0 : SpaceTime → ℝ) z) = 0 := by
    simp [ordinaryNorm,Pi.zero_apply]
  have hSourceZero : sourceNorm τ (0 : SpaceTime → Space) = 0 := by simp [sourceNorm,shellL2]
  obtain ⟨B,hB,hBR,_⟩ := exists_acousticDrive_trace_of_ordinary_estimate hT hρ₀ hρ hDensity hK hC hP
    ha hA (fun f => hSolve
      ((WithLp.fstL 2 ℝ ℝ Space).lipschitz.comp_memLp (WithLp.fstL 2 ℝ ℝ Space).map_zero (Lp.memLp f))
      ((WithLp.sndL 2 ℝ ℝ Space).lipschitz.comp_memLp (WithLp.sndL 2 ℝ ℝ Space).map_zero (Lp.memLp f))) (by
        intro f g hf hg Z
        let Y := Z.congr_rhs (f' := f) (J' := g+0) EventuallyEq.rfl (by rw [add_zero])
        simpa only [Y,AcousticDriveSolution.congr_rhs,hSourceZero,mul_zero,add_zero] using
          hEst Y (ha.mul hf) hg MemLp.zero)
  have hN : 0 ≤ C*(K+P)*Real.sqrt T := by positivity
  obtain ⟨S,hS,hSR⟩ := exists_acousticMassDriveOperator hT hN hc hMax B hB hBR
  refine ⟨S,hS,hSR,?_,?_⟩
  · intro J hJ Z
    let Y := Z.congr_rhs (f' := 0) (J' := 0+J) EventuallyEq.rfl (by rw [zero_add])
    have h0 : AEStronglyMeasurable (fun z => a z*(0:ℝ)) μ := by
      simpa only [mul_zero] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : SpaceTime => (0:ℝ)) μ)
    have he := hEst Y h0 (MemLp.zero : MemLp (0 : SpaceTime → Space) 2 μ) hJ
    have hLoc := (le_add_left le_rfl).trans he
    simp only [hScalarZero,hOrdinaryZero,mul_zero,zero_add,← mul_assoc] at hLoc
    simpa only [Y,AcousticDriveSolution.congr_rhs] using hLoc
  · intro g J hJ Z
    let q (z : SpaceTime) := (g z).fst
    let F (z : SpaceTime) := (g z).snd
    have hq : MemLp q 2 μ :=
      (WithLp.fstL 2 ℝ ℝ Space).lipschitz.comp_memLp
        (WithLp.fstL 2 ℝ ℝ Space).map_zero (Lp.memLp g)
    have hF : MemLp F 2 μ :=
      (WithLp.sndL 2 ℝ ℝ Space).lipschitz.comp_memLp
        (WithLp.sndL 2 ℝ ℝ Space).map_zero (Lp.memLp g)
    have hp : (fun z => a z*(c z^2*(g z).fst)) = q := by
      funext z
      change (c z^2)⁻¹*(c z^2*q z) = q z
      rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (hne z)),one_mul]
    have he := hEst (f := fun z => c z^2*(g z).fst) (F := F) (J := J)
      Z (by rw [hp]; exact hq.1) hF hJ
    rw [hp] at he
    have hTime : (τ univ)^((2:ℝ)⁻¹) = (ENNReal.ofReal T)^(1/2:ℝ) := by
      rw [show τ univ = ENNReal.ofReal T by simp [τ,timeMeasure,Real.volume_Ioc]] <;> norm_num [one_div]
    have hqLp : eLpNorm q 2 μ ≤ ‖g‖ₑ := by
      rw [Lp.enorm_def]
      exact eLpNorm_mono_ae (Eventually.of_forall fun z =>
        WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) (g z))
    have hFLp : eLpNorm F 2 μ ≤ ‖g‖ₑ := by
      rw [Lp.enorm_def]
      exact eLpNorm_mono_ae (Eventually.of_forall fun z =>
        WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (g z))
    have hq₀ := (ordinaryNorm_le_spacetimeL2 hq).trans (mul_le_mul' hqLp le_rfl)
    have hF₀ := (ordinaryNorm_le_spacetimeL2 hF).trans (mul_le_mul' hFLp le_rfl)
    rw [hTime] at hq₀ hF₀
    exact he.trans ((mul_le_mul' le_rfl
      (add_le_add (add_le_add hq₀ (mul_le_mul' le_rfl hF₀)) le_rfl)).trans_eq
        (by simp only [add_mul,one_mul]; ac_rfl))

end ChaplyginBlowup.Acoustic
