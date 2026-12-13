import ChaplyginBlowup.PreparedPacketCylinderFirstOrder
import ChaplyginBlowup.SoundProfileCompletedNewtonReadouts

/-! The lifted-flow inputs come from the completed levels themselves,
on their original cylinder and on both closed time faces. -/

noncomputable section

open Set
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 10000000 in
theorem ClosedSoundProfilePrefix.closedLevel_firstOrder
    {T a R Peak : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    (hT : 0 < T) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    0 ≤ Bflow ∧ ∀ i ∈ Finset.Icc 1 N, ∀ z ∈ Ω, ‖V i z‖ ≤ Bflow ∧ ‖fderivWithin ℝ (V i) Ω z‖ ≤ 5*Bflow := by
  intro S Ω V Bword Bflow
  have h := P.preparedLevelReadouts hT hPeak hAmp
  refine ⟨h.2.1,?_⟩
  intro i hi z hz
  have hWords := h.2.2.1 i hi
  have hLevel := P.completedStateWords hT hAmp i hi
  have hSmooth : ContDiffOn ℝ ∞ (V i) Ω := hLevel.1
  have hPer (z : SpaceTime) (hz : z ∈ S) : Function.Periodic (fun θ => V i (z,θ)) (2*Real.pi) := hLevel.2.1 z hz
  have hBounds (t : Icc (0:ℝ) T) (j m : ℕ) (hjm : j+m ≤ 1) :
      let F := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre (V i)) j t m
      MeasureTheory.MemLp F ∞ (profileCylinderMeasure 0 R) ∧
      MeasureTheory.lpNorm F ∞ (profileCylinderMeasure 0 R) ≤ Bword*weight 1 P.A P.r := by
    have hj : j ≤ 3 := by omega
    obtain ⟨_,_,hMem,hCap⟩ := hWords t j hj m
    have hW := weight_mono_order P.exponent_nonneg P.radius_one_le (show m+j ≤ 1 by omega)
    simpa only [inv_one] using And.intro hMem (hCap.trans (mul_le_mul_of_nonneg_left hW (zero_le_one.trans h.1)))
  have hSize := preparedPacketCylinder_firstOrder_of_measuredWords hT (V i) hSmooth hPer hBounds z hz
  simpa only [Bflow,mul_assoc] using hSize

end ChaplyginBlowup.Acoustic
