import ChaplyginBlowup.ClosedPhysicalMixedSobolevTrace
import ChaplyginBlowup.SoundProfileMeanConjugatedForce
import ChaplyginBlowup.WeightedInverseSourceClosedTrace

/-! Construct the actual mean-force traces used by the Chapter 3 inverse.
The time-L² array and the closed traces all represent the same force. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray Angle DerivativeWeight TimeSobolev

set_option maxHeartbeats 8500000 in
theorem exists_closedMeanSource_SobolevTraces_of_integrand {T p a R A r C : ℝ}
    (hT : 0 < T) (hp : 0 < p) (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (hC : 0 ≤ C) {n : ℕ} (hn : 1 ≤ n)
    (b : SpaceTime → Space) (V : ℕ → SoundProfile) (G : SpaceTime → SoundState) (o : ℕ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let χ := conjugatingWeight a R
    let μ := densityMeasure (fun x => (χ x)^2)
    let ν : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
    let F := profileSoundFibre (meanProfileIntegrandWithin S n b V)
    let W (j l : ℕ) (t : I) := profileSlabTimeWordJet transverseLabelAngleAxis 1 F j t l
    let g (z : SpaceTime) := χ z.2 • energyPairMap ((G z).snd,(G z).fst)
    ContDiffOn ℝ ∞ G S → ContDiffOn ℝ ∞ b S →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) (S ×ˢ univ)) →
    EqOn G (fun z => -averageOf p (fun θ => profileKnownForce n (b z) V (z,θ)+
      (inner ℝ (b z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O →
    (∀ j ≤ 2, ∀ (t : I) l, MemLp (W j l t) 2 (μ.prod ν) ∧
      lpNorm (W j l t) 2 (μ.prod ν) ≤ C*weight (l+j+o) A r) →
    ∃ Ssrc S₁ : List Space → Trace T EnergySpace,
      let src (w : List Space) := traceToLp hT.le (Ssrc w)
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Ssrc w t)) ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S₁ w t)) ∧
      (∀ w (t : I), (Ssrc w t : Space → AcousticFibre) =ᵐ[volume] orderedDerivative w (fun x => g (t,x))) ∧
      (∀ w (t : I), (S₁ w t : Space → AcousticFibre) =ᵐ[volume] orderedDerivative w (profileSlabTimeSlice T g 1 t)) ∧
      (∀ w (t : I), HasDerivWithinAt (traceExtension hT.le (Ssrc w)) (S₁ w t) I t) ∧
      (∀ m, HasTimeL2SpatialWeakDerivativesTo m src) ∧
      (∀ᵐ t ∂timeMeasure T, (src [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x)) ∧
      AEStronglyMeasurable g ((timeMeasure T).prod (volume : Measure Space)) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => g (projIcc 0 T hT.le t,x)) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT.le (Ssrc []) t : Space → AcousticFibre)) := by
  intro I S O χ μ ν F W g hG hb hV hSource hW
  have hg : ContDiffOn ℝ ∞ g S := ((conjugatingWeight_contDiff a R).comp contDiff_snd).contDiffOn.smul
    (energyPairMap.contDiff.comp_contDiffOn (hG.snd.prodMk hG.fst))
  let B (j l : ℕ) := 3*C*weight (l+j+o) (max A 33) r
  have hB (j : ℕ) (_ : j ≤ 2) (l : ℕ) : 0 ≤ B j l := by dsimp only [B,weight]; positivity
  have hJet (j : ℕ) (hj : j ≤ 2) (t : I) (l : ℕ) :
      let J (x : Space) := orderedWordJet axis (profileSlabTimeSlice T g j t) x l
      MemLp J 2 volume ∧ lpNorm J 2 volume ≤ B j l :=
    closedMeanSource_conjugatedMixedL2_of_integrand hT hp ha hR hA hr hC hn
      (b := b) (V := V) (G := G) j l o t hG hb hV hSource (fun i _ => hW j hj t i)
  obtain ⟨U,D,hU,hD,hURep,hDRep,hTime⟩ := exists_closedPhysicalMixedSobolevTraces hT g hg B hB hJet
  have hU₀ (t : I) : (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x) := hURep [] t
  let f (z : SpaceTime) := (G z).snd
  let Q (z : SpaceTime) := (G z).fst
  have he : (fun z => energyPairMap (χ z.2 * f z,χ z.2 • Q z)) = g := by
    funext z
    change energyPairMap (χ z.2 • (f z,Q z)) = _
    rw [map_smul]
  have hInput := weightedInverseSource_of_closedPhysicalTrace (a := a) (R := R) hT.le f Q U hU
    (he.symm ▸ hg.continuousOn) (fun t => (congrArg (fun P : SpaceTime → AcousticFibre =>
      (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => P (t,x)) he).mpr (hU₀ t))
  rw [show (fun z => energyPairMap (conjugatingWeight a R z.2*f z,conjugatingWeight a R z.2 • Q z)) = g from he] at hInput
  refine ⟨U,D,hU,hD,hURep,hDRep,hTime,hInput.1,hInput.2.1,hInput.2.2.1,?_⟩
  filter_upwards [hInput.2.2.2,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht hti
  rw [projIcc_of_mem hT.le (Ioc_subset_Icc_self hti)]
  exact ht

end ChaplyginBlowup.Acoustic
