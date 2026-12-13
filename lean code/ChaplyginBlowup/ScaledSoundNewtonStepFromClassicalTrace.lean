import ChaplyginBlowup.ScaledSoundPhysicalNewtonEquation
import ChaplyginBlowup.ScaledSoundReflectedInverseReadouts

/-! The pointwise linear equation and all the scaled estimates of the
reflected correction refer to the same physical trace. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 10000000 in
theorem exists_scaledSoundNewtonStep_of_classicalInverseTrace
    {T freq a R : ℝ} (hT : 0 < T) (hf : 0 < freq) (ha : 0 ≤ a)
    (hR : 0 < R) (b : ℕ) (hb : 3 ≤ b) (u : ScaledSoundCorrectionSpace hT.le hf b)
    (c c' s : SpaceTime → ℝ) (v w : SpaceTime → Space)
    (hc : ContDiff ℝ 2 c) (hs : ContDiff ℝ 2 s) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hvS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hwS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => w (t,x)))
    (hcS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hsS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => s (t,x)))
    (hSolve : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, soundLinearization v c w s (t,x) = -soundResidual v c (t,x))
    (hExt : EqOn c' c (Icc 0 T ×ˢ (univ : Set Space)))
    (hcEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (L : SlabEnergy T →L[ℝ] Trace T EnergySpace) (src : SlabEnergy T) (U : Trace T EnergySpace)
    (hL : ∀ q, soundTraceReflection T (L q) = L (soundSlabReflection T q))
    (hRef : soundSlabReflection T src = src)
    (hInit : acousticScalarL2 (U (leftEndpoint hT.le)) = 0) :
    let χ := conjugatingWeight a R
    let W := jointEnergyTrace hT.le (L src)
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le U (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    (∀ t : Icc (0:ℝ) T, (U t : Space → AcousticFibre) =ᵐ[volume]
      fun x => χ x • energyPairMap (s (t,x),w (t,x))) →
    (∀ t : Icc (0:ℝ) T, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b u t : Space → AcousticFibre)
      =ᵐ[volume] fun x => χ x • soundPerturbation v c (t,x)) →
    ∀ (bound : ℕ → ℝ),
    (∀ m, ∃ Wm : ScaledSoundCorrectionSpace hT.le hf (b+m),
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 (b+m) Wm = U ∧ ‖Wm‖ ≤ bound m) →
    let A := weightedSoundRestLinear hT.le hf b a hR
    let B := weightedSoundBilinear hT.le hf ha hR b (by omega)
    ∃ (h : ScaledSoundCorrectionSpace hT.le hf b) (H : ∀ m, ScaledSoundCorrectionSpace hT.le hf (b+m)),
      angularFourierFactor • (A h+B u h+B h u) = -(angularFourierFactor • (A u+B u u)) ∧
      scaledSoundCorrectionConstraint hT.le hf b h = 0 ∧
      (∀ m, lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m) (H m) = h) ∧
      (∀ m, scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 (b+m) (H m) = U) ∧
      ∀ m, ‖H m‖ ≤ bound m := by
  intro χ W hRep hPhysical hBase bound hLift A B
  have hLifts := exists_constrainedScaledSoundReadouts_of_reflectedInverse hT hf b c c' hExt hcEven L src U
    hL hRef hRep hInit bound hLift
  let h := hLifts.choose
  have hAll := hLifts.choose_spec
  let H := hAll.choose
  have hData := hAll.choose_spec
  have hTrace (t : Icc (0:ℝ) T) :
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b h t : Space → AcousticFibre)
        =ᵐ[volume] fun x => χ x • energyPairMap (s (t,x),w (t,x)) := by
    rw [hData.1]
    exact hPhysical t
  have hEq : angularFourierFactor • (A h+B u h+B h u) = -(angularFourierFactor • (A u+B u u)) :=
    scaledSoundPhysicalNewtonEquation_of_classicalCorrection hT hf ha hR b hb u h v w c s
      hv hw hc hs hvS hwS hcS hsS hSolve hBase hTrace
  let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
  have hHigh (m : ℕ) : scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 (b+m) (H m) = U := by
    have hLow := scaledSlabSobolevBaseTrace_lower (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m) (H m)
    exact hLow.symm.trans ((congrArg Z (hData.2.2.1 m)).trans hData.1)
  exact ⟨h,H,hEq,hData.2.1,hData.2.2.1,hHigh,hData.2.2.2⟩

end ChaplyginBlowup.Acoustic
