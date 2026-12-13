import ChaplyginBlowup.SoundSymmetricEvolution
import Mathlib.Tactic

/-! The original positive sound-speed and subsonic margins are inherited
by the actual physical Newton trial under the fixed low-order error cap. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem preparedSoundTrial_range_of_error {d D ν e c₀ δc : ℝ} {v₀ δv : Space}
    (hν : 0 ≤ ν) (hcₗ : d+e ≤ c₀) (hcᵤ : c₀ ≤ D-e)
    (hSub : ‖v₀‖+(1+ν)*e ≤ ν*c₀)
    (hδc : |δc| ≤ e) (hδv : ‖δv‖ ≤ e) :
    d ≤ c₀+δc ∧ c₀+δc ≤ D ∧ ‖v₀+δv‖ ≤ ν*(c₀+δc) := by
  have hLow : -e ≤ δc := (abs_le.mp hδc).1
  have hHigh : δc ≤ e := (abs_le.mp hδc).2
  refine ⟨by linarith only [hcₗ,hLow],by linarith only [hcᵤ,hHigh],?_⟩
  have hSpeed : ‖v₀+δv‖ ≤ ‖v₀‖+e := (norm_add_le _ _).trans (add_le_add le_rfl hδv)
  have hδ := mul_le_mul_of_nonneg_left hLow hν
  linarith only [hSpeed,hSub,hδ]

theorem preparedSoundTrial_range_of_fibre_error {d D ν e : ℝ} (hν : 0 ≤ ν)
    (base correction : AcousticFibre)
    (hcₗ : d+e ≤ base.fst+1) (hcᵤ : base.fst+1 ≤ D-e)
    (hSub : ‖base.snd‖+(1+ν)*e ≤ ν*(base.fst+1)) (hError : ‖correction‖ ≤ e) :
    d ≤ (base+correction).fst+1 ∧ (base+correction).fst+1 ≤ D ∧
      ‖(base+correction).snd‖ ≤ ν*((base+correction).fst+1) := by
  have hδc : |correction.fst| ≤ e := Real.norm_eq_abs _ ▸
    (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) correction).trans hError
  have hδv : ‖correction.snd‖ ≤ e :=
    (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) correction).trans hError
  have h := preparedSoundTrial_range_of_error hν hcₗ hcᵤ hSub hδc hδv
  have hAdd : (base+correction).fst+1 = base.fst+1+correction.fst := by
    change base.fst+correction.fst+1 = base.fst+1+correction.fst
    ring
  rw [hAdd]
  exact h

end ChaplyginBlowup.Acoustic
