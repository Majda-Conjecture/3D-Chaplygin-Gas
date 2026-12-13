import ChaplyginBlowup.SoundProfileAngleFirstWordBounds

/-! Read the two unnormalized bounds of an angle-first coordinate word
from the estimates on the same physical profile normalized by its slice
amplitude. The amplitude is held fixed after taking the derivatives. -/

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem closedProfile_angleFirstWord_le_amplitude_mul {T a R : ℝ} (hT : 0 < T)
    (F : SpaceTime × ℝ → E) (t : Icc (0:ℝ) T) (m k j : ℕ) (l : Fin m → Fin 3)
    {amp : ℝ} (hamp : 0 < amp) (H₂ H₀ : ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let F' (z : ℝ × (Space × ℝ)) := F ((z.1,z.2.1),z.2.2)
    let J := profileSlabTimeWordJet transverseLabelAngleAxis amp⁻¹ F' k t (m+j)
    let A := orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) F
    let dirs := ((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)
    let out (x : Space × ℝ) := orderedDerivativeWithin S dirs (fun z => A (z,x.2)) (t,x.1)
    let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi)))
    let weighted (x : Space × ℝ) := conjugatingWeight a R x.1 • out x
    ContDiffOn ℝ ∞ F Ω → (∀ z ∈ S, Periodic (fun θ => F (z,θ)) (2*Real.pi)) →
    MemLp J 2 (profileCylinderMeasure a R) → lpNorm J 2 (profileCylinderMeasure a R) ≤ H₂ →
    MemLp J ∞ (profileCylinderMeasure 0 R) → lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ H₀ →
    (∀ x, ‖out x‖ ≤ amp*H₀) ∧ MemLp weighted 2 ν ∧
      eLpNorm weighted 2 ν ≤ ENNReal.ofReal (amp*H₂) := by
  intro I S Ω F' J A dirs out ν weighted hF hPer hJ₂ h₂ hJ₀ h₀
  let normalized (x : Space × ℝ) := conjugatingWeight a R x.1 • (amp⁻¹ • out x)
  obtain ⟨hpoint,hm,hbound⟩ := closedProfile_angleFirstWord_le_physicalJet
    hT F t m k j l amp⁻¹ H₂ H₀ hF hPer hJ₂ h₂ hJ₀ h₀
  have hnorm : MemLp normalized 2 ν := hm
  have hsize : lpNorm normalized 2 ν ≤ H₂ := hbound
  have he (x : Space × ℝ) : amp • (amp⁻¹ • out x) = out x := by
    rw [smul_smul,mul_inv_cancel₀ hamp.ne',one_smul]
  have hw : weighted = amp • normalized := by
    funext x
    change conjugatingWeight a R x.1 • out x = amp • (conjugatingWeight a R x.1 • (amp⁻¹ • out x))
    rw [smul_comm amp (conjugatingWeight a R x.1),he]
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [← he x,norm_smul,Real.norm_of_nonneg hamp.le]
    exact mul_le_mul_of_nonneg_left (hpoint x.1 x.2) hamp.le
  · rw [hw]
    exact hnorm.const_smul amp
  · rw [hw,eLpNorm_const_smul,Real.enorm_of_nonneg hamp.le,← ofReal_lpNorm hnorm,
      ← ENNReal.ofReal_mul hamp.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsize hamp.le)

end ChaplyginBlowup.Acoustic
