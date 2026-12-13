import ChaplyginBlowup.ScaledSoundCorrectionFromWeakInverse
import ChaplyginBlowup.ManuscriptInverseContinuousSourceBounds

/-! Apply the two time estimates to the very pressure and velocity whose
spatial estimates came from the manuscript's weighted inverse. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 20000000 in
theorem exists_scaledSoundCorrection_of_manuscriptInverseSpatialBounds :
    ∃ D : ℝ, 1 ≤ D ∧
    ∀ {T a R freq P A : ℝ} (hT : 0 < T), 0 ≤ a → 1 ≤ R → a ≤ (3:ℝ)/2 → (hf : 1 ≤ freq) →
      2 ≤ P → 0 < A → ∀ {bLin j a₀ dHigh : ℕ}, 3 ≤ bLin → bLin+2 ≤ j →
    ∀ (c f : SpaceTime → ℝ) (v F : SpaceTime → Space) (W : SlabEnergy T),
    ContDiff ℝ 2 c → ContDiff ℝ 2 v → ClosedBackgroundSobolevPath hT c 1 → ClosedBackgroundSobolevPath hT v 0 →
    ∀ (d C₀ V₀ : ℝ), 0 < d →
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ c (t,x) ∧ c (t,x) ≤ C₀ ∧ ‖v (t,x)‖ ≤ V₀) →
    IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F
      (fun z => (conjugatingWeight a R z.2)⁻¹*(W z).fst)
      (fun z => (conjugatingWeight a R z.2)⁻¹ • (W z).snd) →
    ∀ (U S S₁ Z Z₁ : List Space → Trace T EnergySpace),
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t)) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S₁ w t)) →
    (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (S w)) (S₁ w t) (Icc 0 T) t) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z w t)) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z₁ w t)) →
    (∀ t, (Z [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x)) →
    (∀ t, (Z₁ [] t : Space → AcousticFibre) =ᵐ[volume] fun x => directional (1,0) (soundPerturbation v c) (t,x)) →
    let χ := conjugatingWeight a R
    let g (z : SpaceTime) := energyPairMap (χ z.2*f z,χ z.2 • F z)
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    AEStronglyMeasurable g ((timeMeasure T).prod (volume : Measure Space)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => g (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) →
    (∀ t, (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x)) →
    ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (Ebg : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (3:ℝ)^(bLin+3)*weightedInverseBackgroundSobolevNorm (bLin+2) Z Γ Ebg ≤ P^a₀ →
    ‖spatialSobolevTraceSize Z (bLin+2)‖ ≤ A → ‖spatialSobolevTraceSize Z₁ bLin‖ ≤ A →
    let src (l : List Space) := traceToLp hT.le (S l)
    (∀ m, HasTimeL2SpatialWeakDerivativesTo m src) →
    let B (i : ℕ) := manuscriptBackgroundSobolevNorm i Z Γ Ebg
    let growth (i : ℕ) := P^(dHigh*(i+1)^2)*Real.exp ((dHigh:ℝ)*((i:ℝ)+1)^5)
    (∀ i, bLin ≤ i → angularFourierFactor*‖spatialSobolevTraceSize U i‖ ≤ growth i*
      (angularFourierFactor*weightedInverseSourceSobolevNorm src i+
        B i*(angularFourierFactor*weightedInverseSourceSobolevNorm src bLin))) →
    let K := growth j*Real.sqrt T
    let Klo := growth (bLin+2)*Real.sqrt T*(2+angularFourierFactor*P^a₀)
    let H := 6*(D*(2:ℝ)^(9*j^2))^2*(1+A)^2
    let Bt := ‖spatialSobolevTraceSize Z j‖+‖spatialSobolevTraceSize Z₁ (j-1)‖
    let p := zero_lt_one.trans_le hf
    ∃ h : ScaledSoundCorrectionSpace hT.le p j,
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 j h = U [] ∧
      ‖h‖ ≤ angularFourierFactor*H*(2+K+Klo)*(‖spatialSobolevTraceSize S j‖+
        ‖spatialSobolevTraceSize S₁ (j-1)‖+(B j+Bt)*‖spatialSobolevTraceSize S (bLin+2)‖) := by
  apply Exists.imp _ exists_scaledSoundCorrection_of_weakInverseSpatialBounds
  intro D hD'
  rcases hD' with ⟨hD,hRate⟩
  constructor
  · exact hD
  intro T a R freq P A hT ha hR hUpper hf hP hA bLin j a₀ dHigh hb hj
    c f v F W hc hv Pc Pv d C₀ V₀ hd hRange hPair U S S₁ Z Z₁ hU hS hS₁ hSt hZ hZ₁ hZ₀ hZ₁₀
    χ g hURep hg hGS hGS₀ Γ Ebg hFixed hZLow hZRateLow src hSrc B growth hSpatial K Klo H Bt p
  have hSource :
      ∀ᵐ t ∂timeMeasure T, (src [] t : Space → AcousticFibre) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre) := by
    filter_upwards [traceToLp_ae hT.le (S [])] with t ht
    change src [] t = _ at ht
    rw [ht]
  obtain ⟨hHigh,hLow⟩ := manuscriptWeightedInverse_continuous_source_bounds (dHigh := dHigh)
    hT hP hj Z Γ Ebg U S src hS hSrc hSource hFixed hSpatial
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hK₀ : 0 ≤ K := by dsimp only [K,growth]; positivity
  have hKlo₀ : 0 ≤ Klo := by dsimp only [Klo,growth]; positivity [angularFourierFactor_pos]
  have hB₀ : 0 ≤ B j := by dsimp only [B,manuscriptBackgroundSobolevNorm]; positivity
  have hLow' : ‖spatialSobolevTraceSize U (bLin+2)‖ ≤ Klo*‖spatialSobolevTraceSize S (bLin+2)‖ := by
    simpa only [Klo,growth,show (1+(1+angularFourierFactor*P^a₀)) = 2+angularFourierFactor*P^a₀ by ring] using hLow
  exact hRate hT ha hR hUpper hf hb hj c f v F W hc hv Pc Pv d C₀ V₀ hd hRange
    hPair U S S₁ Z Z₁ hU hS hS₁ hSt hZ hZ₁ hZ₀ hZ₁₀ hURep hg hGS hGS₀
    hA hB₀ hK₀ hKlo₀ hZLow hZRateLow hHigh hLow'

end ChaplyginBlowup.Acoustic
