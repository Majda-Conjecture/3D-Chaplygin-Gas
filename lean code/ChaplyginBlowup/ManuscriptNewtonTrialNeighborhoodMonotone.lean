import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry

/-! A stronger radial budget may be used by the same Newton inverse. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

theorem ManuscriptNewtonTrialNeighborhood.mono_radial_budget
    {T freq : ℝ} {hT : 0 ≤ T} {hf : 0 < freq}
    {d D ν Cinv κ₀ Qmax ε₀ ε C dLow Bphys G a R γ : ℝ} {bLin b : ℕ}
    {base : ScaledSoundCorrectionSpace hT hf b} (hε : ε₀ ≤ ε)
    (h : ManuscriptNewtonTrialNeighborhood hT hf d D ν Cinv κ₀ Qmax ε₀ C dLow Bphys G a R γ bLin b base) :
    ManuscriptNewtonTrialNeighborhood hT hf d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base := by
  intro z hz hz₀ lifts c v B hc hv sc sv rep hB hBRep
  obtain ⟨trial⟩ := h z hz hz₀ lifts c v B hc hv sc sv rep hB hBRep
  exact ⟨{ trial with envelope_small := trial.envelope_small.trans (ENNReal.ofReal_le_ofReal hε) }⟩

end ChaplyginBlowup.Acoustic
