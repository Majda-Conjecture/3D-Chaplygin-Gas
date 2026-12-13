import ChaplyginBlowup.SoundProfileFiniteRecursionPrefix
import ChaplyginBlowup.SoundProfileFiniteResidualWordSum

/-! Closed identification preserves the actual weighted cylinder norms,
including time-endpoint derivatives and both membership assertions. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Acoustic
open Ray

theorem ClosedProfileCylinderBounds.congr_closed
    {T a R A r : ℝ} {q : ℕ} {amp : Icc (0:ℝ) T → ℝ}
    {V W : SoundProfile} {H : ℕ → ℝ}
    (bound : ClosedProfileCylinderBounds T a R A r q amp V H)
    (same : EqOn W V ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))) :
    ClosedProfileCylinderBounds T a R A r q amp W H := by
  have hEq : EqOn (profileSoundFibre W) (profileSoundFibre V)
      (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))) :=
    fun w hw => congrArg soundFibreEquiv (same ⟨⟨hw.1,mem_univ _⟩,mem_univ _⟩)
  exact fun t j hj m => (profileSlabTimeWordJet_congr_closed hEq (amp t)⁻¹ t j m).symm ▸ bound t j hj m

end ChaplyginBlowup.Acoustic
