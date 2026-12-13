import ChaplyginBlowup.SoundProfileCoefficients
import ChaplyginBlowup.ProfileRemainder

/-! Apply the finite coefficient identity to the original Chaplygin
residual on its physical phase graph. -/

noncomputable section

open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 5500000 in
theorem soundResidual_eqOn_profilePowers {O : Set SpaceTime} (hO : IsOpen O)
    (N : ℕ) {freq : ℝ} (hf : freq ≠ 0)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ContDiffOn ℝ 1 Z O) (hφ : ContDiffOn ℝ 1 φ O)
    (hV : ∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ 1 (V j) (O ×ˢ (univ : Set ℝ))) :
    let U (z : SpaceTime) := Z z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    EqOn (soundResidual (fun z => (U z).fst) (fun z => (U z).snd))
      (fun z => soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) z+
        ∑ k ∈ range (2*N+1), (freq⁻¹)^k • soundProfileCoefficient N k Z φ V (phaseGraph freq φ z)) O := by
  intro U z hz
  have hZn := (hZ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hφn := (hφ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hVn (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      DifferentiableAt ℝ (V j) (phaseGraph freq φ z) :=
    ((hV j hj).contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hz,mem_univ _⟩)).differentiableAt (by simp)
  have hP (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      HasFDerivAt (fun w => (freq⁻¹)^j • V j (phaseGraph freq φ w))
        ((freq⁻¹)^j • (profileSlowJet (V j) (phaseGraph freq φ z) +
          freq • profileFastJet (V j) (phaseGraph freq φ z) (fderiv ℝ φ z))) z := by
    simpa only [Pi.smul_def,Function.comp_def] using
      (hasFDerivAt_profile_on_phaseGraph hφn (hVn j hj)).const_smul ((freq⁻¹)^j)
  have hUn : DifferentiableAt ℝ U z :=
    (hZn.hasFDerivAt.add (HasFDerivAt.fun_sum hP)).differentiableAt
  have hU := soundJetResidual_eq_soundResidual hUn.fst hUn.snd
  have hBase := soundJetResidual_eq_soundResidual hZn.fst hZn.snd
  simp only [Prod.mk.eta] at hU hBase
  change soundResidual (fun w => (U w).fst) (fun w => (U w).snd) z =
    soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) z +
      ∑ k ∈ range (2*N+1), (freq⁻¹)^k • soundProfileCoefficient N k Z φ V (phaseGraph freq φ z)
  rw [← hU,← hBase]
  exact soundJetResidual_eq_profile_powers N hf hZn hφn hVn

/-- If the first N coefficients vanish, the actual physical residual
increment has the required inverse-frequency power. -/
theorem soundResidual_profile_remainder {O : Set SpaceTime} (hO : IsOpen O)
    (N : ℕ) {freq : ℝ} (hf : 1 ≤ freq)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ContDiffOn ℝ 1 Z O) (hφ : ContDiffOn ℝ 1 φ O)
    (hV : ∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ 1 (V j) (O ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ O)
    (hCancel : ∀ k < N, soundProfileCoefficient N k Z φ V (phaseGraph freq φ z) = 0) :
    let U (w : SpaceTime) := Z w+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ w)
    let c (k : ℕ) := soundProfileCoefficient N k Z φ V (phaseGraph freq φ z)
    ‖soundResidual (fun w => (U w).fst) (fun w => (U w).snd) z-
      soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) z‖ ≤
      (freq⁻¹)^N * ∑ k ∈ range (2*N+1), ‖c k‖ := by
  intro U c
  have h := soundResidual_eqOn_profilePowers hO N (zero_lt_one.trans_le hf).ne' hZ hφ hV hz
  change soundResidual (fun w => (U w).fst) (fun w => (U w).snd) z =
    soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) z+
      ∑ k ∈ range (2*N+1), (freq⁻¹)^k • c k at h
  rw [h,add_sub_cancel_left]
  apply finite_profile_remainder_le (range (2*N+1)) (fun k : ℕ => k) c
    (inv_nonneg.mpr (zero_le_one.trans hf)) (inv_le_one_of_one_le₀ hf) N
  intro k hk
  apply sum_eq_zero
  intro j hj
  have he : j = k := (mem_filter.mp hj).2
  exact hCancel j (by omega)

end ChaplyginBlowup.Acoustic
