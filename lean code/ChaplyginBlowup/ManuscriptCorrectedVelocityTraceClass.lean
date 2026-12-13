import ChaplyginBlowup.ManuscriptCorrectedVelocityTimeAgreement
import ChaplyginBlowup.ClosedSoundVelocityTimeAndSpaceRates
import ChaplyginBlowup.WeightedCorrectedVelocityTraceEnvelope
import ChaplyginBlowup.WeightedFlowSpatialEnvelopePointwise

/-! The three velocity time slices read from one corrected graph use the
same physical weight and the same closed slab as the actual velocity. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev DerivativeWeight
open Sobolev (angularFourierFactor)

set_option maxHeartbeats 2500000 in
/-- Project the actual time traces to the velocity, then apply the weighted
Sobolev estimate and pointwise embedding to those same three slices. -/
theorem exists_manuscriptCorrectedVelocity_orderEnvelope_of_timeTraces :
    ∃ Cemb : ℝ, 1 ≤ Cemb ∧ ∀ {T a R H K A D G : ℝ},
      0 < T → 0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R →
      1 ≤ H → 1 ≤ K → 0 ≤ A → 1 ≤ D → 1 ≤ G →
      Real.log H+Real.log K+A ≤ D*G →
      ∀ (v : SpaceTime → Space) (U : Fin 3 → List Space → Trace T EnergySpace)
        (ζ : Fin 3 → ℝ → Space → AcousticFibre),
      ContDiff ℝ 2 v → ContDiffOn ℝ ∞ v (Icc (0:ℝ) T ×ˢ (univ : Set Space)) →
      (∀ (t : Icc (0:ℝ) T) x, (ζ 0 t x).snd = v (t,x)) →
      (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) →
      (∀ i t, Continuous (ζ i t)) →
      (∀ i m t, HasSpatialWeakDerivativesTo m (fun w => U i w t)) →
      (∀ i (t : Icc (0:ℝ) T), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • ζ i t x) →
      (∀ i m, angularFourierFactor*‖spatialSobolevTraceSize (U i) m‖ ≤ H*weight m A K) →
      let V : Fin 3 → SpaceTime → Space := ![v,directional (1,0) v,directional (1,0) (directional (1,0) v)]
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      (∀ i (t : Icc (0:ℝ) T) x, (ζ i t x).snd = V i (t,x)) ∧
      ∀ i (t : Icc (0:ℝ) T),
        let f (x : Space) := V i (t,x)
        ContDiff ℝ ∞ f ∧ ∀ m : ℕ,
          let J := iteratedFDeriv ℝ m f
          let B := Real.exp (Cemb*(D+10)*G*((m:ℝ)+1)^16)
          MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, χ x*‖J x‖ ≤ B := by
  obtain ⟨Cemb,hCemb,embed⟩ := exists_weightedSpatialPointwise_of_orderEnvelope (E := Space)
  refine ⟨Cemb,hCemb,?_⟩
  intro T a R H K A D G hT ha ha' hR hH hK hA hD hG hCost v U ζ hv hvS hBase hTime hζ hU hRep hSob V χ μ
  obtain ⟨hv₁,hv₂⟩ := manuscriptCorrectedVelocity_timeRates_agree hT v hv ζ hTime hBase
  have hEq (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) : (ζ i t x).snd = V i (t,x) := by
    fin_cases i
    · exact hBase t x
    · exact hv₁ t x
    · exact hv₂ t x
  have hRate := closedSlab_velocityTimeAndSpaceRates hT hv hvS
  have hSmooth (i : Fin 3) : ContDiffOn ℝ ∞ (V i) (Icc (0:ℝ) T ×ˢ (univ : Set Space)) := by
    fin_cases i
    · exact hvS
    · exact hRate.1
    · exact hRate.2.1
  have hL2 := weightedCorrectedVelocityTrace_orderEnvelope ha ha' hR hH hK hA hG hD hCost U hU
    (fun i t => ζ i t) (fun i t => hζ i t) hRep hSob
  refine ⟨hEq,?_⟩
  intro i t f
  have hf : ContDiff ℝ ∞ f := contDiffOn_univ.mp ((hSmooth i).comp
    ((contDiff_const : ContDiff ℝ ∞ fun _ : Space => (t:ℝ)).prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hRead (m : ℕ) : MemLp (iteratedFDeriv ℝ m f) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m f) 2 μ ≤ Real.exp ((D+10)*G*((m:ℝ)+1)^16) := by
    have hSlice : (fun x => (ζ i t x).snd) = f := funext (hEq i t)
    simpa only [hSlice] using hL2 i m t
  have hLarge : 1 ≤ D+10 := hD.trans (le_add_of_nonneg_right (by norm_num))
  have hcost' : D+10 ≤ Cemb*(D+10) := le_mul_of_one_le_left (zero_le_one.trans hLarge) hCemb
  have hPoint := embed (by rwa [abs_of_nonneg ha]) hR hLarge hG hf hRead
  refine ⟨hf,?_⟩
  intro m J B
  exact ⟨(hRead m).1,(hRead m).2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost' (zero_le_one.trans hG))
      (by positivity))),hPoint m⟩

end ChaplyginBlowup.Acoustic
