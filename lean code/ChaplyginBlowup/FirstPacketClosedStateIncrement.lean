import ChaplyginBlowup.OuterSelectedSeedInputsAtMach

/-! The physical seed and its specified first Newton child on their closed
comparison interval. Both coordinates use the same time and spatial point. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed

def FirstPacketStateIncrementOnSeed (seed first : Flow) (T μ : ℝ) : Prop :=
  ∀ (t : Icc (0:ℝ) T) x, ‖first.v t x-seed.v t x‖ ≤ μ^2 ∧
    ‖(first.ρ t x)⁻¹-(seed.ρ t x)⁻¹‖ ≤ μ^2

end ChaplyginBlowup.Seed
