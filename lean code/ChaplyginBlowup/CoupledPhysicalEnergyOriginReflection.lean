import ChaplyginBlowup.JacobiEulerianTraceOriginReflection
import ChaplyginBlowup.CoupledEnergyOperatorSymmetry

/-! The physical source maps, the acoustic drive and the Eulerian
Jacobi trace identify the reflection of the same coupled fixed point. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 10000000 in
theorem coupledPhysicalEnergy_commutes_of_fixedPoint {T : ℝ} (hT : 0 < T)
    {ρ : SpaceTime → ℝ} (A Ω : SpaceTime → Space →L[ℝ] Space)
    (F : SlabEnergy T →L[ℝ] MassSlabL2 T ρ)
    (B : MassSlabL2 T ρ →L[ℝ] SlabEnergy T)
    (P : SlabEnergy T →L[ℝ] MassSlabL2 T ρ)
    (U : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ) (W : MassSlabL2 T ρ →L[ℝ] Trace T SpatialL2)
    (S : SlabEnergy T →L[ℝ] Trace T EnergySpace)
    (Q : SlabEnergy T →L[ℝ] MassSlabL2 T ρ) (G : SlabEnergy T →L[ℝ] Trace T EnergySpace) :
    let σ := (timeMeasure T).prod (volume : Measure Space)
    let μ := slabMassMeasure T ρ
    let r (z : SpaceTime) := (z.1,-z.2)
    let K := P.comp (jointEnergyTrace hT.le)
    let D := S.comp (B.comp U)
    let J := (acousticVectorInsert.compLeftContinuous ℝ (Icc (0:ℝ) T)).comp W
    ‖K.comp D‖ ≤ 1/2 →
    (∀ f, Q f = F f+K (S (f+B (U (Q f)))) ∧ G f = J (Q f)+S (f+B (U (Q f)))) →
    (∀ f : SlabEnergy T, (F f : SpaceTime → Space) =ᵐ[μ] fun z => (f z).snd) →
    (∀ u : MassSlabL2 T ρ, (B u : SpaceTime → AcousticFibre) =ᵐ[σ] fun z => energyPairMap (0,-A z (u z))) →
    (∀ f : SlabEnergy T, (P f : SpaceTime → Space) =ᵐ[μ] fun z => -Ω z ((f z).snd)) →
    (∀ g, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (W g) t x = U g (t,x)) →
    ∀ (hR : MeasurePreserving r μ μ), σ ≪ μ →
    (∀ᵐ z ∂σ, A (r z) = A z) → (∀ᵐ z ∂σ, Ω (r z) = Ω z) →
    (∀ g, soundMassSlabReflection hR (U g) = U (soundMassSlabReflection hR g)) →
    (∀ f, soundTraceReflection T (S f) = S (soundSlabReflection T f)) →
    ∀ f, soundMassSlabReflection hR (Q f) = Q (soundSlabReflection T f) ∧
      soundTraceReflection T (G f) = G (soundSlabReflection T f) := by
  intro σ μ r K D J hSmall hFixed hF hB hP hW hR hAc hA hΩ hU hS
  let RV := soundMassSlabReflection hR
  let RF := soundSlabReflection T
  let RE := soundTraceReflection T
  obtain ⟨hFR,hBR,hPR⟩ := coupledSourceOperators_commute_soundReflection A Ω F B P hR hAc hA hΩ hF hB hP
  have hB' (g : MassSlabL2 T ρ) : RF (B (U g)) = B (U (RV g)) := by
    rw [hBR,hU]
  have hK (e : Trace T EnergySpace) : RV (K e) = K (RE e) := by
    change RV (P (jointEnergyTrace hT.le e)) = P (jointEnergyTrace hT.le (soundTraceReflection T e))
    rw [hPR,jointEnergyTrace_soundTraceReflection]
  have hJ : ∀ g, RE (J g) = J (RV g) :=
    jacobiEulerianTrace_commutes_originReflection hT hR hAc U W hW hU
  exact coupledEnergyOperator_commutes_of_fixedPoint F J (B.comp U) K S hSmall Q G hFixed
    RV RF RE hFR hJ hB' hK hS

end ChaplyginBlowup.Acoustic
