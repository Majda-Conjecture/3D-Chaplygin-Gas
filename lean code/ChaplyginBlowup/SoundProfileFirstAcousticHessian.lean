import ChaplyginBlowup.SoundProfileHessian
import ChaplyginBlowup.ProfileAngularSmooth

/-! Identify the signed enthalpy term of the actual second sound wave
with the first angular derivative of the original leading shape. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 10500000 in
/-- Apply the enthalpy split to the literal first acoustic coefficient
and its zero-mean primitive. The remainder uses the same sound field. -/
theorem exists_enthalpyHessian_split_of_firstAcousticSound {freq : ℝ} (hfq : 0 < freq)
    {c b φ r : Space → ℝ} {f : ℝ → ℝ} {x : Space}
    (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ)
    (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f) (hc₀ : c x ≠ 0)
    (M : Space →L[ℝ] Space) (a u : Space) (strength : ℝ) (ha : a = strength • u)
    (hCoeff : b x = 2*⟪gradient φ x,M a⟫/(c x*‖gradient φ x‖^2)) :
    let g := normalizedPrimitive (2*Real.pi) f
    let d := (fun y => (freq^2)⁻¹*(b y*scalarPhaseEval freq φ g y))+r
    let H (k : Space → ℝ) := fderiv ℝ (gradient k) x
    let P (k : Space → ℝ) (y : Space) := (1-k y^2)/2
    let s := ⟪gradient φ x,M u⟫*deriv f (freq*φ x)
    ∃ E : Space →L[ℝ] Space,
      H (P (c+d))-H (P c) = leadingPacketEnthalpyHessian (gradient φ x) strength s+E ∧
      ‖E‖ ≤ |c x| * (‖secondSoundProfileHessianRemainder freq b φ g x‖+‖H r‖)+
        |d x| * ‖H (c+d)‖+‖gradient d x‖*‖gradient c x‖+
        ‖gradient c x+gradient d x‖*‖gradient d x‖ := by
  intro g d H P s
  let F : ℝ × ℝ → ℝ := f ∘ Prod.snd
  have hF : ContDiff ℝ ∞ F := hf.comp contDiff_snd
  have hPrimitive : ContDiff ℝ ∞ g := by
    have h := normalizedPrimitive_joint_contDiff (F := F) (show 0 ≤ 2*Real.pi by positivity) hF
    exact h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun β : ℝ => ((0:ℝ),β)))
  have hFirst : deriv g = f := funext fun β => (normalizedPrimitive_hasDerivAt (2*Real.pi) hf.continuous β).deriv
  have hLead : b x*scalarPhaseEval freq φ (deriv (deriv g)) x =
      2*strength*s/(c x*‖gradient φ x‖^2) := by
    rw [hFirst,hCoeff,ha,map_smul,real_inner_smul_right]
    dsimp only [scalarPhaseEval,s]
    ring
  exact exists_enthalpyHessian_split_of_phase_profile hfq hc hb hφ hr hPrimitive hc₀ strength s hLead

end ChaplyginBlowup.Acoustic
