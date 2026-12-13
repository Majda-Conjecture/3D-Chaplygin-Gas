import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-! The three-dimensional Chaplygin gas equations. Spatial derivatives are Fréchet derivatives over ℝ.
Time starts at zero, where the time derivative is taken from the right. -/
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace ChaplyginBlowup

abbrev Space := EuclideanSpace ℝ (Fin 3)

def axis (i : Fin 3) : Space := PiLp.single 2 i 1

def divergence (v : Space → Space) (x : Space) : ℝ :=
  ∑ i, fderiv ℝ v x (axis i) i

def curl (v : Space → Space) (x : Space) : Space :=
  let A := fderiv ℝ v x
  !₂[A (axis 1) 2 - A (axis 2) 1,
     A (axis 2) 0 - A (axis 0) 2,
     A (axis 0) 1 - A (axis 1) 0]

/-- The Frobenius norm of the velocity gradient at a point. -/
def jacobianSize (v : Space → Space) (x : Space) : ℝ :=
  Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (fderiv ℝ v x (axis i) j) ^ 2)

structure Data where
  v : Space → Space
  ρ : Space → ℝ

structure Flow where
  v : ℝ → Space → Space
  ρ : ℝ → Space → ℝ

def Flow.trace (u : Flow) : Data := ⟨u.v 0, u.ρ 0⟩

/-- The density is positive, the fields are jointly smooth in space and time on [0, T) up to t = 0, and the continuity and momentum equations hold pointwise. -/
structure SolvesOn (u : Flow) (T : ℝ) : Prop where
  positiveTime : 0 < T
  smoothV : ContDiffOn ℝ ∞ (Function.uncurry u.v) (Ico 0 T ×ˢ (univ : Set Space))
  smoothRho : ContDiffOn ℝ ∞ (Function.uncurry u.ρ) (Ico 0 T ×ˢ (univ : Set Space))
  positiveRho : ∀ t ∈ Ico 0 T, ∀ x, 0 < u.ρ t x
  mass : ∀ t ∈ Ico 0 T, ∀ x,
    derivWithin (fun a => u.ρ a x) (Ici 0) t +
      divergence (fun y => u.ρ t y • u.v t y) x = 0
  momentum : ∀ t ∈ Ico 0 T, ∀ x,
    derivWithin (fun a => u.v a x) (Ici 0) t + fderiv ℝ (u.v t) x (u.v t x) +
      ((u.ρ t x)⁻¹ ^ 3) • gradient (u.ρ t) x = 0

def AgreesBefore (u w : Flow) (T : ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, u.v t = w.v t ∧ u.ρ t = w.ρ t

/-- The solution with the prescribed data exists on [0, T) and has no smooth extension to any longer interval. -/
def MaximalFrom (u : Flow) (d : Data) (T : ℝ) : Prop :=
  u.trace = d ∧ SolvesOn u T ∧
  ∀ S : ℝ, T < S → ¬ ∃ w : Flow, SolvesOn w S ∧ AgreesBefore u w T

end ChaplyginBlowup
