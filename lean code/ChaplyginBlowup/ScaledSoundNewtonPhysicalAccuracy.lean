import ChaplyginBlowup.ScaledSoundCorrectionFinitePhysicalBudget
import ChaplyginBlowup.ScaledSoundCorrectionFiniteCarleman
import ChaplyginBlowup.ScaledSoundCorrectionPhysicalTimeJets
import ChaplyginBlowup.ScaledSoundPhysicalCorrectionDifference

/-! The finite-order error estimates hold for the actual physical
difference between the Newton limit and the fixed approximate profile. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 18500000 in
theorem exists_physicalSoundNewtonCorrection_of_carlemanBound (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T freq a R G A radius : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → Real.log freq ≤ G → ∀ {b : ℕ}, q+4 ≤ b →
      let p := zero_lt_one.trans_le hf
      ∀ (base w : ScaledSoundCorrectionSpace hT.le p b),
      let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le p (b+m) →L[ℝ] ScaledSoundCorrectionSpace hT.le p b :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      carlemanOrderNorm radius freq P w ≤ ENNReal.ofReal (Real.exp A) →
      ∀ (uExact uBase : Icc (0:ℝ) T → Space → AcousticFibre),
      (∀ t, Continuous (uExact t)) → (∀ t, Continuous (uBase t)) →
      (∀ t, (Z (base+w) t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • uExact t x) →
      (∀ t, (Z base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • uBase t x) →
      ∃ (U : Fin 3 → List Space → Trace T EnergySpace) (z : Fin 3 → ℝ → Space → AcousticFibre),
        ContDiff ℝ 2 (fun y : SpaceTime => z 0 y.1 y.2) ∧
        (∀ (i : Fin 2) t x, HasDerivAt (fun s => z i.castSucc s x) (z i.succ t x) t) ∧
        (∀ (t : Icc (0:ℝ) T) x, z 0 t x = uExact t x-uBase t x) ∧
        (∀ i (t : Icc (0:ℝ) T), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => conjugatingWeight a R x • z i t x) ∧
        (∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t)) ∧
        let bound := Real.exp (A+(q+4:ℝ)*G)
        (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) q‖ ≤ bound) ∧
        ∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
          conjugatingWeight a R x*‖orderedDerivative (l.map axis) (z i t) x‖ ≤ C*bound := by
  obtain ⟨C,hC,hBudget⟩ := exists_scaledSoundCorrection_weightedPhysicalBudget q
  refine ⟨C,hC,?_⟩
  intro T freq a R G A radius hT hf ha hUpper hR hG b hqb p base w P Z hw uExact uBase
    hExact hBase hExactRep hBaseRep
  have hFinite : carlemanOrderNorm radius freq P w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw
  obtain ⟨U,hU₀,hU,hUt⟩ := exists_allOrderTimeLayers_of_finiteCorrectionCarlemanNorm
    (radius := radius) hT p b w hFinite
  obtain ⟨z,hz,hzC,hzTime,hzRep⟩ := exists_physicalTimeJets_of_weightedCorrectionLayers hT ha hUpper hR U hU hUt
  let zClosed (i : Fin 3) (t : Icc (0:ℝ) T) := z i t
  have hCorr (t : Icc (0:ℝ) T) : (Z w t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • z 0 t x := by
    have h := hzRep 0 t
    rw [hU₀] at h
    exact h
  have hDiff := physicalSoundCorrection_eq_sub_of_baseTrace hT.le p b base w uExact uBase (zClosed 0)
    hExact hBase (fun t => hzC 0 t) hExactRep hBaseRep hCorr
  have hAccuracy := @hBudget T freq a R G A radius hT hf ha hUpper hR hG b hqb w hw U hU hUt hU₀
    zClosed (fun i t => hzC i t) hzRep
  exact ⟨U,z,hz,hzTime,hDiff,hzRep,hU,hAccuracy⟩

end ChaplyginBlowup.Acoustic
