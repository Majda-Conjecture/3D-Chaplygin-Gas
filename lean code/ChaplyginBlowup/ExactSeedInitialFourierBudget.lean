import ChaplyginBlowup.SeedCorrectedInitialSobolev

/-! The physical Fourier budget shared by the exact seed producer and
the fixed-Mach reference construction. -/

noncomputable section
namespace ChaplyginBlowup.Seed
open Sobolev

/-- The exact initial velocity and density satisfy the same Mach exponent as the finite seed. -/
def ExactSeedInitialFourierBudget (s cap : ℝ) (f : Flow) : Prop :=
  ∃ vBudget cBudget : ℝ,
    (∀ i : Fin 3, HasNormAtMost s (fun x : Space => f.v 0 x i) vBudget) ∧
    HasNormAtMost s (fun x : Space => f.ρ 0 x-1) cBudget ∧
    HasNormAtMost s (fun x : Space => (f.ρ 0 x)⁻¹-1) cBudget ∧ 3*vBudget+cBudget ≤ cap

end ChaplyginBlowup.Seed
