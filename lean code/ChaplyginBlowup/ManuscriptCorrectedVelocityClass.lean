import ChaplyginBlowup.ManuscriptCorrectedSoundWordClass
import ChaplyginBlowup.ManuscriptCorrectedVelocityTraceClass

/-! The actual corrected graph supplies the velocity and both time layers
used by the complete particle-flow class on the same closed slab. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Newton DerivativeWeight
open Sobolev (angularFourierFactor)

set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 17500000 in
theorem exists_manuscriptCorrectedVelocityClass :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {T freq a R G : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → 1 ≤ G → Real.log freq ≤ G → ∀ {b : ℕ}, 4 ≤ b →
      let p := zero_lt_one.trans_le hf
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let E : Type := ScaledSoundCorrectionSpace hT.le p b
      let X (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le p (b+m)
      let P (m : ℕ) : X m →L[ℝ] E :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      ∀ (base z : E) (u : I → Space → AcousticFibre) (v : SpaceTime → Space),
      (∀ t, Continuous (u t)) → ContDiff ℝ 2 v → ContDiffOn ℝ ∞ v S →
      (∀ (t : I) x, v (t,x) = (u t x).snd) →
      (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) →
      carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (2*G)) →
      carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ 1 →
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      let v₁ := directional (1,0) v
      let v₂ := directional (1,0) v₁
      let V : Fin 3 → SpaceTime → Space := ![v,v₁,v₂]
      ∃ (U : Fin 3 → List Space → Trace T EnergySpace) (ζ : Fin 3 → ℝ → Space → AcousticFibre)
        (H K A : ℝ),
        1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ A ∧ Real.log H+Real.log K+A ≤ C*G ∧
        (∀ i (t : I) x, (ζ i t x).snd = V i (t,x)) ∧
        (∀ (t : I) x, ζ 0 t x = u t x) ∧
        (∀ i t, Continuous (ζ i t)) ∧
        (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) ∧
        (∀ i (t : I), (U i [] t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • ζ i t x) ∧
        (∀ i k t, HasSpatialWeakDerivativesTo k (fun l => U i l t)) ∧
        (∀ i m, angularFourierFactor*‖spatialSobolevTraceSize (U i) m‖ ≤ H*weight m A K) ∧
        (∀ i (l : List (Fin 3)) (t : I) x,
          χ x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ H*weight l.length A K) ∧
        ∀ (i : Fin 3) (t : I),
          let f (x : Space) := V i (t,x)
          ContDiff ℝ ∞ f ∧ ∀ (m : ℕ),
            let J := iteratedFDeriv ℝ m f
            let B := Real.exp (C*G*((m:ℝ)+1)^16)
            MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, χ x*‖J x‖ ≤ B := by
  obtain ⟨C₀,hC₀,read⟩ := exists_manuscriptCorrectedSoundWordClass (B := 2) (by norm_num)
  obtain ⟨Cemb,hCemb,readVelocity⟩ := exists_manuscriptCorrectedVelocity_orderEnvelope_of_timeTraces
  let D := max 1 C₀
  let C := Cemb * (D+10)
  have hD : 1 ≤ D := le_max_left _ _
  have hD₁ : 1 ≤ D+10 := hD.trans (le_add_of_nonneg_right (by norm_num))
  have hC : D+10 ≤ C := le_mul_of_one_le_left (zero_le_one.trans hD₁) hCemb
  refine ⟨C,hD₁.trans hC,?_⟩
  intro T freq a R G hT hf ha ha' hR hG hLog b hb p I S E X P W base z u v hu hv hvS hSame hRep hBase hCorr
    χ μ v₁ v₂ V
  obtain ⟨U,ζ,_,hζ,hζ₀,hTime,hζRep,hU,H,K,A,hH,hK,hA,hCost,hClass⟩ :=
    @read T freq a R G hT hf ha ha' hR hG hLog b hb base z u hu hRep hBase hCorr
  have hs₀ (t : I) (x : Space) : (ζ 0 t x).snd = v (t,x) := by rw [hζ₀ t x,hSame t x]
  have hCost' : Real.log H+Real.log K+A ≤ D*G :=
    hCost.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (zero_le_one.trans hG))
  have hSob (i : Fin 3) (m : ℕ) : angularFourierFactor*‖spatialSobolevTraceSize (U i) m‖ ≤ H*weight m A K :=
    by simpa only [weight,mul_assoc] using (hClass m).1 i
  obtain ⟨hs,hBounds⟩ := readVelocity hT ha ha' hR hH hK hA hD hG hCost' v U ζ hv hvS hs₀ hTime hζ hU hζRep hSob
  have hLarge : D ≤ C := (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤10)).trans hC
  exact ⟨U,ζ,H,K,A,hH,hK,hA,hCost'.trans (mul_le_mul_of_nonneg_right hLarge (zero_le_one.trans hG)),
    hs,hζ₀,hζ,hTime,hζRep,hU,hSob,(fun i l t x => by
      simpa only [χ,weight,mul_assoc] using (hClass l.length).2 i l le_rfl t x),hBounds⟩

end ChaplyginBlowup.Acoustic
