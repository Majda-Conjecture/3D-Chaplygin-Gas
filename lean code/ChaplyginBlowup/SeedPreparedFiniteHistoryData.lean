import ChaplyginBlowup.SeedActualFiniteProfileCone

/-! The common physical input for estimates on a finite seed history.
All estimates consume the same flow, phase, amplitudes and finite family
produced by the manuscript recurrence. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev

theorem exists_preparedFiniteSeedHistory :
    ∃ τ₀ μ₀ speed A Q At Qt Bn Rn P rad H Ht : ℝ, 0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧
      0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ Bn ∧ 0 < Rn ∧ 1 ≤ P ∧ 0 < rad ∧ 0 < H ∧ 0 < Ht ∧
      ∀ X₀ ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ →
        ∀ (N : ℕ), 2 ≤ N →
        ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
          (P₂ : SoundProfile) (V : ℕ → SoundProfile) (K : Set Space),
          PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt Bn Rn P rad H Ht N w φ m a P₂ V K := by
  exact exists_actualSeed_finiteProfiles_with_construction

end ChaplyginBlowup.Seed
