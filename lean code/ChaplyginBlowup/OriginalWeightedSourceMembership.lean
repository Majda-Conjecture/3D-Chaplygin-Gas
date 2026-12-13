import ChaplyginBlowup.CoupledEnergyRepresentation
import ChaplyginBlowup.ConjugatingWeight

/-! Read the two original weighted forcings from their joint zero-order
Sobolev representative. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The physical scalar and vector inputs to the Neumann solve are the
components of the single original source array. -/
theorem weightedSoundSource_memLp_of_timeSpatialRepresentative {T a R : ℝ}
    (S : TimeL2 T EnergySpace) {f : SpaceTime → ℝ} {F : SpaceTime → Space} :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let w := conjugatingWeight a R
    let G (z : SpaceTime) := energyPairMap (w z.2*f z,w z.2 • F z)
    AEStronglyMeasurable G μ → (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), S t x = G (t,x)) →
    MemLp (fun z => w z.2*f z) 2 μ ∧ MemLp (fun z => w z.2 • F z) 2 μ := by
  intro μ w G hG hSG
  let P := productL2Slices (E := AcousticFibre) (μ := timeMeasure T) (ν := (volume : Measure Space))
  let D : SlabEnergy T := P.symm S
  have hS : P D = S := P.apply_symm_apply S
  have hD := productL2Slices_ae D
  change ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (P D) t x = D (t,x) at hD
  rw [hS] at hD
  have hEq : (D : SpaceTime → AcousticFibre) =ᵐ[μ] G := by
    apply ae_eq_of_ae_ae_eq (Lp.aestronglyMeasurable D) hG
    filter_upwards [hD,hSG] with t hd hg
    filter_upwards [hd,hg] with x hd hg
    exact hd.symm.trans hg
  have hL : MemLp G 2 μ := (memLp_congr_ae hEq).mp (Lp.memLp D)
  exact ⟨(WithLp.fstL 2 ℝ ℝ Space).comp_memLp' hL,(WithLp.sndL 2 ℝ ℝ Space).comp_memLp' hL⟩

end ChaplyginBlowup.Acoustic
