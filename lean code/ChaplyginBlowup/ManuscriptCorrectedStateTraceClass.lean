import ChaplyginBlowup.WeightedCorrectedVelocityTraceEnvelope
import ChaplyginBlowup.WeightedFlowSpatialEnvelopePointwise

/-! The sound component and the velocity component of the corrected state
share the original time layers, the physical weight, and the order bound. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev DerivativeWeight
open Sobolev (angularFourierFactor)

set_option maxHeartbeats 5500000 in
/-- Evaluate each sound–velocity time trace before applying the spatial
Sobolev embedding, keeping the original weight outside the derivative. -/
theorem exists_weightedCorrectedState_orderEnvelope_of_timeTraces :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {T a R H K A D G : ℝ},
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → 1 ≤ H → 1 ≤ K → 0 ≤ A → 1 ≤ D → 1 ≤ G →
      Real.log H+Real.log K+A ≤ D*G →
      ∀ (U : Fin 3 → List Space → Trace T EnergySpace) (ζ : Fin 3 → ℝ → Space → AcousticFibre),
      (∀ i t, Continuous (ζ i t)) →
      (∀ i m t, HasSpatialWeakDerivativesTo m (fun w => U i w t)) →
      (∀ i (t : Icc (0:ℝ) T), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • ζ i t x) →
      (∀ i m, angularFourierFactor*‖spatialSobolevTraceSize (U i) m‖ ≤ H*weight m A K) →
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      ∀ (i : Fin 3) (t : Icc (0:ℝ) T),
        ContDiff ℝ ∞ (ζ i t) ∧ ∀ m : ℕ,
          let J := iteratedFDeriv ℝ m (ζ i t)
          let B := Real.exp (C*(D+10)*G*((m:ℝ)+1)^16)
          MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, χ x*‖J x‖ ≤ B := by
  obtain ⟨C,hC,embed⟩ := exists_weightedSpatialPointwise_of_orderEnvelope (E := AcousticFibre)
  refine ⟨C,hC,?_⟩
  intro T a R H K A D G ha ha' hR hH hK hA hD hG hCost U ζ hζ hU hRep hSob χ μ i t
  obtain ⟨V,hV,hVs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives (U i) (hU i)
  have hχ := conjugatingWeight_contDiff a R
  have hBase : (fun x => χ x • ζ i t x) = (V [] t : Space → AcousticFibre) :=
    Measure.eq_of_ae_eq ((hRep i t).symm.trans (hV [] t)) (hχ.continuous.smul (hζ i t)) (V [] t).continuous
  have hWeighted : ContDiff ℝ ∞ (fun x => χ x • ζ i t x) := hBase ▸ hVs [] t
  have hRead : (fun x => (χ x)⁻¹ • (χ x • ζ i t x)) = ζ i t := by
    funext x
    rw [smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul]
  have hSmooth : ContDiff ℝ ∞ (ζ i t) := hRead ▸
    (hχ.inv (fun x => (conjugatingWeight_pos a R x).ne')).smul hWeighted
  have hAngle : 1 ≤ angularFourierFactor := by
    unfold angularFourierFactor
    refine (Real.le_sqrt zero_le_one (by positivity)).mpr ?_
    have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
    simpa only [one_pow] using (one_le_pow₀ hπ : 1 ≤ (2*Real.pi)^3)
  have hG₀ := zero_le_one.trans hG
  have hD' : 1 ≤ D+10 := hD.trans (le_add_of_nonneg_right (by norm_num))
  have hL (m : ℕ) : MemLp (iteratedFDeriv ℝ m (ζ i t)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m (ζ i t)) 2 μ ≤ Real.exp ((D+10)*G*((m:ℝ)+1)^16) := by
    obtain ⟨hMem,hBound⟩ := weightedPhysicalJetBounds_of_sobolevTrace ha ha' hR (U i) (hU i)
      (fun s => ζ i s) (fun s => hζ i s) (hRep i) m t
    refine ⟨hMem,hBound.trans ?_⟩
    let y := (m:ℝ)+1
    let loss := (3:ℝ)^m*((2:ℝ)^(m+4*(m+1)^3)*(2:ℝ)^m)
    have hY : 0 ≤ y^16 := by dsimp only [y]; positivity
    have hNorm : ‖spatialSobolevTraceSize (U i) m‖ ≤ H*weight m A K :=
      (le_mul_of_one_le_left (norm_nonneg _) hAngle).trans (hSob i m)
    have hSize : H*weight m A K ≤ Real.exp ((D+2)*G*y^16) := by
      refine (scaledWeight_le_orderEnvelope hH hK hA m).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right (by linarith only [hCost,hG] : Real.log H+Real.log K+A+2 ≤ (D+2)*G) hY
    calc
      _ ≤ loss*‖spatialSobolevTraceSize (U i) m‖ := by
        simp only [loss,mul_assoc]
        have hScale : ‖spatialSobolevTraceSize (U i) m‖ ≤ (2:ℝ)^m*‖spatialSobolevTraceSize (U i) m‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScale (by positivity)) (by positivity)
      _ ≤ loss*(H*weight m A K) := mul_le_mul_of_nonneg_left hNorm (by dsimp only [loss]; positivity)
      _ ≤ Real.exp (8*y^16)*Real.exp ((D+2)*G*y^16) :=
        mul_le_mul (flow_traceCoordinateLoss_le_exp m) hSize (by unfold weight; positivity) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        change Real.exp (8*y^16+(D+2)*G*y^16) ≤ Real.exp ((D+10)*G*y^16)
        exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hG) hY])
  have hPoint := embed (by rwa [abs_of_nonneg ha]) hR hD' hG hSmooth hL
  refine ⟨hSmooth,?_⟩
  intro m J B
  have hLarger : D+10 ≤ C*(D+10) := le_mul_of_one_le_left (zero_le_one.trans hD') hC
  exact ⟨(hL m).1,(hL m).2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarger hG₀) (by positivity))),hPoint m⟩

end ChaplyginBlowup.Acoustic
