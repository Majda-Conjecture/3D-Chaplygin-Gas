import ChaplyginBlowup.WeightedInverseZeroOrderReadout
import ChaplyginBlowup.WeightedInverseZeroOrderPolynomialCost

/-! Read the actual order-zero solution with a uniform polynomial budget. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
/-- Start the fixed-order induction on the weighted solution obtained from
the Neumann trace, retaining its actual physical components. -/
theorem exists_weightedInverseZeroOrderReadout_le_pow (a₀ : ℕ) :
    ∃ d : ℕ,
    ∀ {P T I M K a A α κ : ℝ} (hP : 2 ≤ P)
    (hT : 0 < T) (ha : 0 < a) (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hκ : 0 < κ)
    {X v : SpaceTime → Space} {c f ρ β : SpaceTime → ℝ} {G : SpaceTime → Space}
    (D D' : SlabEnergy T) (hD' : ‖D'‖ ≤ 2*‖D‖)
    (L : SlabEnergy T →L[ℝ] Trace T EnergySpace) (hL : ‖L‖ ≤ 2*I)
    (Q : SlabEnergy T →L[ℝ] MassSlabL2 T ρ)
    (J : OrdinaryJacobiSolution X v ρ β (Q D'))
    (Y : AcousticDriveSolution T hT c v f G)
    (hTotal : (jointEnergyTrace hT.le (L D) : SpaceTime → AcousticFibre) =ᵐ[
      (timeMeasure T).prod (volume : Measure Space)] fun z =>
        energyPairMap (Y.state.p z,J.velocity z+Y.state.q z))
    (hρ : ∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x)))
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, a ≤ ρ (t,x) ∧ ρ (t,x) ≤ A)
    (hVol : slabVolume T ≤ ENNReal.ofReal M • slabMassMeasure T ρ)
    (mγ : AEStronglyMeasurable (relativeMassResidual ρ v) (slabVolume T))
    (hγ : ∀ᵐ z ∂slabVolume T, |relativeMassResidual ρ v z| ≤ K)
    (hRate : ‖J.kinematics.Dξ‖ ≤ (α/κ)*‖Q D'‖)
    (hDisp : ‖J.kinematics.ξ‖ ≤ α*‖J.kinematics.Dξ‖)
    {cMin cMax : ℝ} (hMin : 0 < cMin) (hMax : 0 ≤ cMax)
    (hSound : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x) ∧ |c (t,x)| ≤ cMax)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (Bg : List Space → Trace T EnergySpace)
    (hBg : ∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t))
    (hBg₀ : ∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    {aᵥ R Cρ : ℝ} {fext : SpaceTime → ℝ} {Fext : SpaceTime → Space}
    (hcMeas : Measurable c)
    (hρCap : ∀ᵐ z ∂labelSlabMeasure T, |(c z)⁻¹| ≤ Cρ)
    (src : List Space → TimeL2 T EnergySpace)
    (hDrive : (D : SpaceTime → AcousticFibre) =ᵐ[labelSlabMeasure T] fun z =>
      energyPairMap ((c z)⁻¹^2*(conjugatingWeight aᵥ R z.2*fext z),conjugatingWeight aᵥ R z.2 • Fext z))
    (hSrc : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
      energyPairMap (conjugatingWeight aᵥ R x*fext (t,x),conjugatingWeight aᵥ R x • Fext (t,x))),
    T⁻¹ ≤ P^a₀ → a⁻¹ ≤ P^a₀ → κ⁻¹ ≤ P^a₀ →
    I ≤ P^a₀ → M ≤ P^a₀ → K ≤ P^a₀ → A ≤ P^a₀ →
    α ≤ P^a₀ → cMax ≤ P^a₀ → |Cρ| ≤ P^a₀ → ‖Q‖ ≤ P^a₀ →
    ∃ top : PhysicalInverseSpatialReadout J Y 0,
      top.sobolevSize 0 ≤ P^d*weightedInverseSourceSobolevNorm src 0 := by
  obtain ⟨d,hBudget⟩ := exists_weightedInverseZeroOrderCost_le_pow a₀
  refine ⟨d,?_⟩
  intro P T I M K a A α κ hP hT ha hA hM hK hα hκ X v c f ρ β G
    D D' hD' L hL Q J Y hTotal hρ hRange hVol mγ hγ hRate hDisp cMin cMax hMin hMax
    hSound hc hv Bg hBg hBg₀ aᵥ R Cρ fext Fext hcMeas hρCap src hDrive hSrc
    hT₀ ha₀ hκ₀ hI₀ hM₀ hK₀ hA₀ hα₀ hc₀ hρ₀ hQ₀
  have hI : 0 ≤ I := by linarith only [norm_nonneg L,hL]
  obtain ⟨top,hTop⟩ := exists_weightedInverseZeroOrderReadout hT ha hA hM hK hα hκ
    D D' hD' L hL Q J Y hTotal hρ hRange hVol mγ hγ hRate hDisp hMin hMax hSound
    hc hv Bg hBg hBg₀ hcMeas hρCap src hDrive hSrc
  have hC := hBudget (q := ‖Q‖) hP hT ha hκ hI hM hK hA hα hMax
    (norm_nonneg Q) hT₀ ha₀ hκ₀ hI₀ hM₀ hK₀ hA₀ hα₀ hc₀ hρ₀ hQ₀
  exact ⟨top,hTop.trans (mul_le_mul_of_nonneg_right hC (weightedInverseSourceSobolevNorm_nonneg src 0))⟩

end ChaplyginBlowup.Acoustic
