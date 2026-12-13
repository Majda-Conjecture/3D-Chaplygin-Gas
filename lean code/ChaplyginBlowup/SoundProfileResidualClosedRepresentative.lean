import ChaplyginBlowup.SoundProfileExpansion

/-! Newton uses differentiable representatives on the ambient space. The
closed-slab normalized profile residual determines their actual residual
at both temporal endpoints as well as in the interior. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Acoustic

theorem soundResidual_eqOn_normalizedProfile_of_closed_representative {T freq : ℝ}
    (hT : 0 < T) (hf : freq ≠ 0) (N : ℕ)
    (U : SpaceTime → SoundState) (v : SpaceTime → Space) (c φ : SpaceTime → ℝ) (Q : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    (∀ z ∈ S, DifferentiableAt ℝ v z ∧ DifferentiableAt ℝ c z) →
    EqOn (fun z => (v z,c z)) U S →
    EqOn (fun z => freq^N • soundJetResidual (U z) (fderivWithin ℝ U S z)) (Q ∘ phaseGraph freq φ) S →
    EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S := by
  intro S hDiff hAgree hResidual z hz
  have hD : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  obtain ⟨hv,hc⟩ := hDiff z hz
  have hWithin : fderivWithin ℝ U S z = fderiv ℝ (fun y => (v y,c y)) z :=
    (fderivWithin_congr' hAgree.symm hz).trans ((hv.prodMk hc).fderivWithin (hD z hz))
  have hId := hResidual hz
  change freq^N • soundJetResidual (U z) (fderivWithin ℝ U S z) = Q (phaseGraph freq φ z) at hId
  rw [hWithin,← hAgree hz,soundJetResidual_eq_soundResidual hv hc] at hId
  have hCancel : (freq⁻¹)^N*freq^N = 1 := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero N hf)]
  calc
    soundResidual v c z = (freq⁻¹)^N • (freq^N • soundResidual v c z) := by rw [smul_smul,hCancel,one_smul]
    _ = _ := congrArg (fun b : SoundState => (freq⁻¹)^N • b) hId

end ChaplyginBlowup.Acoustic
