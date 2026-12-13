import ChaplyginBlowup.CoupledEnergyRepresentation
import ChaplyginBlowup.ConjugatingWeight

/-! The physical pressure and velocity from the Chapter 3 energy output
give exactly the Chaplygin trace used for the classical readout. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 3000000 in
theorem weightedInverseWeakFields_soundTrace {T a R : ℝ}
    (hT : 0 ≤ T) (c : SpaceTime → ℝ) (hc : Measurable c) (W : SlabEnergy T)
    (U : Trace T EnergySpace)
    (hU : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT U (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) :
    let σ := (timeMeasure T).prod (volume : Measure Space)
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let p (z : SpaceTime) := (χ z)⁻¹*(W z).fst
    let w (z : SpaceTime) := (χ z)⁻¹ • (W z).snd
    let P (z : SpaceTime) := energyPairMap (χ z*(c z^2*p z),χ z • w z)
    AEStronglyMeasurable P σ ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => P (t,x)) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT U t : Space → AcousticFibre)) := by
  intro σ χ p w P
  let Q (z : SpaceTime) := energyPairMap (c z^2*(W z).fst,(W z).snd)
  have hp (z : SpaceTime) : χ z*(c z^2*p z) = c z^2*(W z).fst := by
    change χ z*(c z^2*((χ z)⁻¹*(W z).fst)) = _
    calc
      _ = (χ z*(χ z)⁻¹)*(c z^2*(W z).fst) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (conjugatingWeight_pos a R z.2).ne',one_mul]
  have hw (z : SpaceTime) : χ z • w z = (W z).snd := by
    change χ z • ((χ z)⁻¹ • (W z).snd) = _
    rw [smul_smul,mul_inv_cancel₀ (conjugatingWeight_pos a R z.2).ne',one_smul]
  have hP (z : SpaceTime) : P z = Q z := by
    change energyPairMap (χ z*(c z^2*p z),χ z • w z) = Q z
    rw [hp z,hw z]
  have hW : AEStronglyMeasurable (W : SpaceTime → AcousticFibre) σ := Lp.aestronglyMeasurable W
  have h₁ := (WithLp.fstL 2 ℝ ℝ Space).continuous.comp_aestronglyMeasurable hW
  have h₂ := (WithLp.sndL 2 ℝ ℝ Space).continuous.comp_aestronglyMeasurable hW
  have hQ : AEStronglyMeasurable Q σ :=
    energyPairMap.continuous.comp_aestronglyMeasurable (((hc.pow_const 2).aestronglyMeasurable.mul h₁).prodMk h₂)
  refine ⟨hQ.congr (Eventually.of_forall fun z => (hP z).symm),?_⟩
  filter_upwards [hU,jointEnergyTrace_ae hT U] with t ht hTrace
  filter_upwards [ht,hTrace] with x hx hx'
  exact (hP (t,x)).trans (hx.symm.trans hx')

end ChaplyginBlowup.Acoustic
