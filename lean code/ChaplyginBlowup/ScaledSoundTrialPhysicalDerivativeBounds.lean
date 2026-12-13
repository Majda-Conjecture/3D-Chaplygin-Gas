import ChaplyginBlowup.ScaledSoundCoherentPhysicalTimeLayers
import ChaplyginBlowup.ScaledSoundPhysicalDerivativeBounds
import ChaplyginBlowup.ScaledSoundCorrectionPhysicalTimeJets
import ChaplyginBlowup.ScaledSoundCorrectionPhysicalReadout
import ChaplyginBlowup.ScaledSoundPhysicalCorrectionDifference

/-! The low graph norm bounds the actual velocity and sound corrections
of every qualified trial. The arbitrary-order lifts identify the time
layers, while their norms are not needed for this fixed-order estimate. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 17500000 in
theorem exists_scaledSoundTrial_weightedDerivativeBounds (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T freq a R : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      (ha : 0 ≤ a) → a ≤ (3:ℝ)/2 → 1 ≤ R → ∀ {b : ℕ}, q+4 ≤ b →
      let p := zero_lt_one.trans_le hf
      let E := ScaledSoundCorrectionSpace hT.le p b
      let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      ∀ (base w : E),
      (∀ m, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+m),
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m) u = w) →
      ∀ (uExact uBase : Icc (0:ℝ) T → Space → AcousticFibre),
      (∀ t, Continuous (uExact t)) → (∀ t, Continuous (uBase t)) →
      (∀ t, (Z (base+w) t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • uExact t x) →
      (∀ t, (Z base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • uBase t x) →
      ∃ u : Fin 3 → ℝ → Space → AcousticFibre,
        ContDiff ℝ 2 (fun z : SpaceTime => u 0 z.1 z.2) ∧
        (∀ (i : Fin 2) t x, HasDerivAt (fun s => u i.castSucc s x) (u i.succ t x) t) ∧
        (∀ (t : Icc (0:ℝ) T) x, u 0 t x = uExact t x-uBase t x) ∧
        ∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
          conjugatingWeight a R x*‖orderedDerivative (l.map axis) (u i t) x‖ ≤
            C*(freq^(q+4)*‖w‖) := by
  obtain ⟨C,hC,hPoint⟩ := exists_scaledSoundCorrection_physicalDerivativeBounds q
  refine ⟨C,hC,?_⟩
  intro T freq a R hT hf ha hUpper hR b hb p E Z base w hLifts uExact uBase
    hExact hBase hExactRep hBaseRep
  choose V hV using hLifts
  have hTrace (m : ℕ) : scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+m) (V m) = Z w := by
    have h := scaledSlabSobolevBaseTrace_lower (E := AcousticFibre) hT.le p 2
      (Nat.le_add_right b m) (V m)
    change Z (lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m) (V m)) =
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+m) (V m) at h
    rw [hV m] at h
    exact h.symm
  obtain ⟨U,hU₀,hU,hUt,_⟩ := exists_allOrderTimeLayers_of_scaledSlabSobolevLifts
    (E := AcousticFibre) hT p 2 b (Z w) V hTrace
  obtain ⟨u,hu,huC,huT,huRep⟩ := exists_physicalTimeJets_of_weightedCorrectionLayers
    hT ha hUpper hR U hU hUt
  let uClosed (i : Fin 3) (t : Icc (0:ℝ) T) := u i t
  have hCorr (t : Icc (0:ℝ) T) : (Z w t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • u 0 t x := by
    rw [← hU₀]
    exact huRep 0 t
  have hDiff := physicalSoundCorrection_eq_sub_of_baseTrace hT.le p b base w uExact uBase
    (uClosed 0) hExact hBase (fun t => huC 0 t) hExactRep hBaseRep hCorr
  have hW : scaledSoundCorrectionOfTimeLayers hT.le p b U hU hUt = w :=
    scaledSoundCorrectionOfTimeLayers_eq_of_baseTrace hT p b U hU hUt w hU₀.symm
  have hBound := @hPoint T freq a R hT hf ha hUpper hR b hb U hU hUt uClosed
    (fun i t => huC i t) huRep
  rw [hW] at hBound
  exact ⟨u,hu,huT,hDiff,hBound⟩

end ChaplyginBlowup.Acoustic
