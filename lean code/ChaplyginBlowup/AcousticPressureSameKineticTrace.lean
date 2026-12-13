import ChaplyginBlowup.AcousticDriveSymmetricTrace
import ChaplyginBlowup.AcousticMassRawLeibniz

/-! The kinetic trace in the raw pressure formula is the trace of
the original acoustic drive. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

theorem AcousticDriveSolution.kineticTrace_ae {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space} (Z : AcousticDriveSolution T hT c v f J) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT.le Z.energyTrace t x = energyPairMap (Z.state.p (t,x),Z.state.q (t,x)) := by
  filter_upwards [traceToLp_ae hT.le Z.energyTrace,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t hTrace ht
  let s : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self ht⟩
  change traceToLp hT.le Z.energyTrace t = Z.energyTrace (projIcc 0 T hT.le t) at hTrace
  rw [projIcc_of_mem hT.le s.property] at hTrace
  rw [hTrace]
  exact (Z.trace_rep s).symm

set_option maxHeartbeats 10000000 in
theorem AcousticPressureSpatialData.raw_base_eq_of_same_kineticTrace
    {T κ a R : ℝ} {hT : 0 < T} {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {c f γ : SpaceTime → ℝ} {v u F J : SpaceTime → Space}
    (Z : AcousticDriveSolution T hT c v f J)
    (hC : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (hQ : ∀ t, MemLp (fun x => weightedSymmetricAcousticFeedback a R c v (t,x))
      ∞ (volume : Measure Space))
    (hD : MemLp (fun t : ℝ => spatialCoefficientL2 (hQ t)) ∞ (timeMeasure T))
    (X : TimeL2 T EnergySpace) (W V : Trace T EnergySpace) (hV : V = Z.energyTrace)
    (hW : ∀ t : Icc (0:ℝ) T, (Z.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W t x).fst,(W t x).snd))
    (hX : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (X t x).snd = weightedPressureBase a R v u F γ (t,x))
    (Y : AcousticPressureSpatialData T n κ ρ hρ H Z.source
      (slabSpatialSlices T (acousticVectorL2.compLpL 2 (timeMeasure T)
        (X+boundedL2Multiplier hD (traceToLp hT.le W))))) :
    let U := traceToLp hT.le V
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (Y.raw []) t x = weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) ((U t x).fst,(U t x).snd) := by
  intro U
  have hPair : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT.le W t x = energyPairMap (c (t,x)^2*(U t x).fst,(U t x).snd) := by
    filter_upwards [Z.symmetricTrace_ae W hC hW,Z.kineticTrace_ae] with t h₁ h₂
    filter_upwards [h₁,h₂] with x hx₁ hx₂
    change traceToLp hT.le W t x = energyPairMap
      (c (t,x)^2*(traceToLp hT.le V t x).fst,(traceToLp hT.le V t x).snd)
    rw [hV,hx₂]
    exact hx₁
  have hRaw := AcousticPressureSpatialData.raw_base_eq_of_symmetric hQ hD X (traceToLp hT.le W) U Y hPair
  filter_upwards [hRaw,hX] with t hRawₜ hXₜ
  filter_upwards [hRawₜ,hXₜ] with x hRawₓ hXₓ
  rw [hRawₓ,hXₓ]

end ChaplyginBlowup.Acoustic
