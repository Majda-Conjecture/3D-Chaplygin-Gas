import ChaplyginBlowup.SoundProfileSecondSoundJetBudget
import ChaplyginBlowup.ProfileAngularSmooth

/-! Use the original periodic primitive and its two derivatives in the
physical second sound profile's low-order bounds. -/

noncomputable section

open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Angle

theorem firstAcousticSound_spatialJetCosts {freq B B₁ B₂ P₁ P₂ F F₁ : ℝ} (hfq : 1 ≤ freq)
    {b φ : Space → ℝ} {f : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ)
    (hf : ContDiff ℝ ∞ f) (hPer : Function.Periodic f (2*Real.pi)) (hMean : averageOf (2*Real.pi) f = 0)
    (hF : ∀ β, |f β| ≤ F) (hF₁ : ∀ β, |deriv f β| ≤ F₁) (x : Space) :
    let g := normalizedPrimitive (2*Real.pi) f
    let G := 2*(2*Real.pi)*F
    let lead (y : Space) := (freq^2)⁻¹*(b y*scalarPhaseEval freq φ g y)
    let R := secondSoundProfileHessianRemainder freq b φ g x
    let C := F*(2*B₁*P₁+B*P₂)+G*B₂
    |b x| ≤ B → ‖gradient b x‖ ≤ B₁ → ‖fderiv ℝ (gradient b) x‖ ≤ B₂ →
    ‖gradient φ x‖ ≤ P₁ → ‖fderiv ℝ (gradient φ) x‖ ≤ P₂ →
    |lead x| ≤ (B*G)*(freq^2)⁻¹ ∧ ‖gradient lead x‖ ≤ (G*B₁+B*F*P₁)*freq⁻¹ ∧
      ‖R‖ ≤ C*(freq⁻¹+(freq^2)⁻¹) ∧ ‖fderiv ℝ (gradient lead) x‖ ≤ B*F₁*P₁^2+2*C := by
  intro g G lead R C hB hB₁ hB₂ hP₁ hP₂
  let u : ℝ × ℝ → ℝ := f ∘ Prod.snd
  have hg : ContDiff ℝ ∞ g :=
    (normalizedPrimitive_joint_contDiff (F := u) (show 0 ≤ 2*Real.pi by positivity) (hf.comp contDiff_snd)).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun β : ℝ => ((0:ℝ),β)))
  have hd : deriv g = f := funext fun β => (normalizedPrimitive_hasDerivAt (2*Real.pi) hf.continuous β).deriv
  have hVal : |scalarPhaseEval freq φ g x| ≤ G := by
    have h := normalizedPrimitive_norm_le (show 0 < 2*Real.pi by positivity) hf.continuous hPer hMean
      (fun β => by simpa only [Real.norm_eq_abs] using hF β) (freq*φ x)
    simpa only [Real.norm_eq_abs,scalarPhaseEval] using h
  exact secondSoundProfile_spatialJetCosts hfq hb hφ hg x hB hB₁ hB₂ hP₁ hP₂ hVal
    (by rw [hd]; exact hF _) (by rw [hd]; exact hF₁ _)

end ChaplyginBlowup.Acoustic
