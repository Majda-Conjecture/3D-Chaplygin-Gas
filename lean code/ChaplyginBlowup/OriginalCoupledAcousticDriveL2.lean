import ChaplyginBlowup.CoupledEnergyRepresentation
import ChaplyginBlowup.JacobiRadialForcing
import ChaplyginBlowup.AcousticPotentialVectorPairing
import ChaplyginBlowup.SlabJointCoefficientDifference

/-! The actual unweighted acoustic right-hand sides used at the weighted
Neumann source belong to the same space-time energy class. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

private theorem densityScalarDrive_memLp {T C : ℝ} {c : SpaceTime → ℝ} (mc : Measurable c)
    (hc : ∀ᵐ z ∂labelSlabMeasure T, |c z| ≤ C) (D : SlabEnergy T) :
    MemLp (fun z => c z^2*(D z).fst) 2 (labelSlabMeasure T) := by
  have hC₂ : MemLp (fun z => c z^2) ⊤ (labelSlabMeasure T) := by
    apply memLp_top_of_bound (mc.pow_const 2).aestronglyMeasurable (C^2)
    filter_upwards [hc] with z hz
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  let p := WithLp.fstL 2 ℝ ℝ Space
  have hp : MemLp (fun z => (D z).fst) 2 (labelSlabMeasure T) :=
    p.lipschitz.comp_memLp p.map_zero (Lp.memLp D)
  exact hp.smul hC₂

set_option maxHeartbeats 1400000 in
private theorem pressure_difference_memLp {ν : Measure SpaceTime}
    {A B : SpaceTime → Space →L[ℝ] Space} {g u : SpaceTime → Space}
    (hA : MemLp A ⊤ ν) (hB : MemLp B ⊤ ν) (hg : MemLp g 2 ν) (hu : MemLp u 2 ν) :
    MemLp (fun z => g z-(A z+A z-(B z+B z)) (u z)) 2 ν := by
  let C : SpaceTime → Space →L[ℝ] Space := A+A-(B+B)
  have hAA := MemLp.add (μ := ν) (p := ⊤) (f := A) (g := A) hA hA
  have hBB := MemLp.add (μ := ν) (p := ⊤) (f := B) (g := B) hB hB
  have hC : MemLp C ⊤ ν := MemLp.sub (μ := ν) (p := ⊤) (f := A+A) (g := B+B) hAA hBB
  have hAction := momentum_clm_memLp (M := C) (u := u) hC hu
  exact MemLp.sub (μ := ν) (p := 2) (f := g) (g := fun z => C z (u z)) hg hAction

set_option maxHeartbeats 1600000 in
private theorem ordinaryPressure_forcing_memLp {ν : Measure SpaceTime}
    {v g u : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hA : MemLp (velocityJacobian v) ⊤ ν)
    (hγ : MemLp (relativeMassResidual ρ v) ⊤ ν)
    (hg : MemLp g 2 ν) (hu : MemLp u 2 ν) :
    MemLp (ordinaryJacobiPressureForcing v ρ 0 g u) 2 ν := by
  let K : ℝ →L[ℝ] (Space →L[ℝ] Space) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((2:ℝ)⁻¹ • (1 : Space →L[ℝ] Space))
  let γ := relativeMassResidual ρ v
  let B (z : SpaceTime) := (γ z/2) • (1 : Space →L[ℝ] Space)
  have hKγ : MemLp (fun z : SpaceTime => K (γ z)) ⊤ ν := K.comp_memLp' (f := γ) hγ
  have hEq : (fun z : SpaceTime => K (γ z)) = B := by
    funext z
    change γ z • ((2:ℝ)⁻¹ • (1 : Space →L[ℝ] Space)) = (γ z/2) • (1 : Space →L[ℝ] Space)
    rw [smul_smul,div_eq_mul_inv]
  have hH : MemLp B ⊤ ν := hEq ▸ hKγ
  have hResult := pressure_difference_memLp (A := velocityJacobian v) (B := B) (g := g) (u := u) hA hH hg hu
  have hForce : ordinaryJacobiPressureForcing v ρ 0 g u =
      fun z => g z-(velocityJacobian v z+velocityJacobian v z-(B z+B z)) (u z) := by
    funext z
    have hz : ((0 : SpaceTime → ℝ) z) • (1 : Space →L[ℝ] Space) = 0 := by
      ext1 x
      change ((0 : SpaceTime → ℝ) z) • x = (0 : Space)
      simp only [Pi.zero_apply,zero_smul]
    simp only [ordinaryJacobiPressureForcing,B,γ,hz,add_zero]
  exact hForce.symm ▸ hResult

set_option maxHeartbeats 1500000 in
/-- The corrected density source and the original Jacobi pressure forcing
can be passed directly to the finite-order acoustic and pressure estimates. -/
theorem originalCoupledAcousticDrive_memLp {T d C : ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hd : 0 < d) (mc : Measurable c)
    (hc : ∀ᵐ z ∂labelSlabMeasure T, |c z| ≤ C)
    (hρ : ∀ᵐ z ∂slabVolume T, d ≤ (c z)⁻¹)
    (hA : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hγ : MemLp (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T))
    (D : SlabEnergy T) (g u : MassSlabL2 T (fun z => (c z)⁻¹)) :
    MemLp (fun z => c z^2*(D z).fst) 2 (labelSlabMeasure T) ∧
    MemLp (ordinaryJacobiPressureForcing v (fun z => (c z)⁻¹) 0 g u) 2 (labelSlabMeasure T) := by
  refine ⟨densityScalarDrive_memLp mc hc D,?_⟩
  have hMass := slabVolume_le_massMeasure hd hρ
  have hLs (x : MassSlabL2 T (fun z => (c z)⁻¹)) :
      MemLp (x : SpaceTime → Space) 2 (slabVolume T) :=
    ((Lp.memLp x).smul_measure ENNReal.ofReal_ne_top).mono_measure hMass
  change MemLp _ 2 ((timeMeasure T).prod (volume : Measure Space))
  rw [← slabVolume_eq_prod T]
  exact ordinaryPressure_forcing_memLp hA hγ (hLs g) (hLs u)

end ChaplyginBlowup.Acoustic
