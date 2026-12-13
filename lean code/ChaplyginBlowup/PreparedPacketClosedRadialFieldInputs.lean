import ChaplyginBlowup.PreparedPacketTrialStateFromPrefix
import ChaplyginBlowup.SoundProfileClosedResidual

/-! Read the differential and state inputs of the radial envelope
from the exact parent and the same approximate field. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 11000000 in
theorem ClosedSoundProfilePrefix.phaseGraph_radialFieldInputs_of_parentMargins
    {T a R Peak freq d D ν e P₀ Kc : ℝ} {N : ℕ}
    {X normal ampDir v : SpaceTime → Space} {c φ : SpaceTime → ℝ}
    {K : Set Space} {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (v z,c z)) φ amp
      (fun z => (f z.2 • ampDir z.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hN : 2 ≤ N) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (hd : 0 < d) (hν : 0 ≤ ν) (he : 0 ≤ e) (hdcap : d⁻¹ ≤ P₀) (hDcap : D ≤ P₀) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let old (z : SpaceTime) : SoundState := (v z,c z)
    let Bword := 1+∑ i ∈ Icc 1 N, ∑ j ∈ range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let Z (z : SpaceTime) : SoundState := old z+∑ i ∈ Icc 1 N, (freq⁻¹)^i •
      (P.mean i z+P.oscillation i (phaseGraph freq φ z))
    (∀ z ∈ S, DifferentiableAt ℝ c z ∧ DifferentiableAt ℝ v z ∧ ‖fderiv ℝ c z‖ ≤ Kc) →
    EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S →
    (∀ z ∈ S, d+2*e ≤ c z ∧ c z ≤ D-2*e ∧ ‖v z‖+2*(1+ν)*e ≤ ν*c z) →
    (N:ℝ)*Bflow*freq⁻¹ ≤ e →
    EqOn (soundResidual v c) 0 S ∧
    ∀ (cNew : SpaceTime → ℝ) (vNew : SpaceTime → Space), EqOn (fun z => (vNew z,cNew z)) Z S →
      ∀ z ∈ S, DifferentiableAt ℝ c z ∧ DifferentiableAt ℝ v z ∧ d ≤ c z ∧ d ≤ cNew z ∧
        ‖v z‖ ≤ ν*D ∧ ‖vNew z‖ ≤ ν*D ∧ ‖fderiv ℝ c z‖ ≤ Kc := by
  intro S old Bword Bflow Z hDiff hResidual hState hClose
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  constructor
  · intro z hz
    obtain ⟨hc,hv,_⟩ := hDiff z hz
    have hOld : DifferentiableAt ℝ old z := hv.prodMk hc
    have hEq := hResidual hz
    change soundJetResidual (v z,c z) (fderivWithin ℝ old S z) = 0 at hEq
    rw [hOld.fderivWithin (hS z hz),soundJetResidual_eq_soundResidual hv hc] at hEq
    exact hEq
  intro cNew vNew hAgree z hz
  obtain ⟨hco₀,hco₁,hvo⟩ := hState z hz
  obtain ⟨hcn₀,hcn₁,hvn⟩ :=
    (P.phaseGraph_trialState_from_parentMargins hT hf hN hPeak hAmp hd hν he hdcap hDcap
      cNew vNew hAgree hState hClose).1 z hz
  obtain ⟨hc,hv,hKc⟩ := hDiff z hz
  have hSpeed (s : ℝ) (u : Space) {p : ℝ} (hp : 0 ≤ p) (hs : s ≤ D)
      (hu : ‖u‖+p ≤ ν*s) : ‖u‖ ≤ ν*D :=
    ((le_add_of_nonneg_right hp).trans hu).trans (mul_le_mul_of_nonneg_left hs hν)
  refine ⟨hc,hv,?_,?_,hSpeed (c z) (v z) (by positivity) (hco₁.trans (sub_le_self _ (by positivity))) hvo,
    hSpeed (cNew z) (vNew z) (by positivity) (hcn₁.trans (sub_le_self _ he)) hvn,hKc⟩
  · linarith only [he,hco₀]
  · linarith only [he,hcn₀]

end ChaplyginBlowup.Acoustic
