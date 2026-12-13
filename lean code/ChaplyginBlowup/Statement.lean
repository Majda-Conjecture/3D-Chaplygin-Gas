import ChaplyginBlowup.SobolevTrajectory
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

/-! Statement of Theorem 1.1. The proof is `ChaplyginBlowup.theorem11_on_actual_positive_history` in `ActualQuantitativeOnPositiveHistory.lean`. -/
noncomputable section

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace ZeroAtInfty ContDiff

namespace ChaplyginBlowup

/-- Fourier transform with phase −x · ξ, used in Theorem 1.1 for the smooth compactly supported initial perturbations. -/
def fourier (f : Space → ℝ) (ξ : Space) : ℂ :=
  ∫ x : Space, Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * (f x : ℂ)

/-- The squared Sobolev norm is an extended nonnegative integral, so a divergent integral cannot satisfy the smallness condition. -/
def hsSq (s : ℝ) (f : Space → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) *
    ∫⁻ ξ : Space, ENNReal.ofReal (((1 + ‖ξ‖ ^ 2) ^ s) * ‖fourier f ξ‖ ^ 2)

def dataSize (s : ℝ) (d : Data) : ℝ≥0∞ :=
  (∑ i : Fin 3, hsSq s (fun x => d.v x i)) ^ (1 / 2 : ℝ) +
    (hsSq s (fun x => d.ρ x - 1)) ^ (1 / 2 : ℝ)

structure InitialDataConditions (d : Data) : Prop where
  smoothV : ContDiff ℝ ∞ d.v
  smoothRho : ContDiff ℝ ∞ (fun x => d.ρ x - 1)
  compactV : HasCompactSupport d.v
  compactRho : HasCompactSupport (fun x => d.ρ x - 1)
  lowerRho : ∃ b : ℝ, 0 < b ∧ ∀ x, b ≤ d.ρ x
  vortical : ∃ x, curl d.v x ≠ 0

/-- The vorticity magnitude at the origin exceeds every positive threshold arbitrarily close to T from the left. -/
def OriginBlowup (u : Flow) (T : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ a ∈ Ico 0 T,
    ∃ t ∈ Ioo a T, K < ‖curl (u.v t) 0‖

def GradientBlowup (u : Flow) (T : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ a ∈ Ico 0 T,
    ∃ t ∈ Ioo a T, ENNReal.ofReal K < eLpNorm (jacobianSize (u.v t)) ⊤ volume

/-- The velocity components and the density perturbation have the same Sobolev regularity in time in Theorem 1.1. -/
def Flow.SobolevRegularity (u : Flow) (s T : ℝ) : Prop :=
  (∀ i : Fin 3, Sobolev.TimeRegularityOn s (Ico 0 T) (fun t x => u.v t x i)) ∧
    Sobolev.TimeRegularityOn s (Ico 0 T) (fun t x => u.ρ t x - 1)

/-- The velocity and density perturbation extend continuously to the final time in the uniform norm on C₀. The velocity and density bounds hold on the closed interval. -/
def EndpointState (u : Flow) (T : ℝ) : Prop :=
  ∃ V : C(Icc (0 : ℝ) T, C₀(Space, Space)),
  ∃ R : C(Icc (0 : ℝ) T, C₀(Space, ℝ)),
    (∀ t : Icc (0 : ℝ) T, (t : ℝ) < T → ∀ x,
      V t x = u.v t x ∧ R t x = u.ρ t x - 1) ∧
    ∀ t : Icc (0 : ℝ) T, ∀ x, ‖V t x‖ ≤ 1 ∧ 1/2 ≤ R t x + 1 ∧ R t x + 1 ≤ 3/2

/-- All qualitative conclusions of Theorem 1.1 concern the same initial data, solution, and final time. -/
structure BlowupExample (s ε : ℝ) (d : Data) (u : Flow) (T : ℝ) : Prop where
  data : InitialDataConditions d
  small : dataSize s d < ENNReal.ofReal ε
  maximal : MaximalFrom u d T
  sobolev : u.SobolevRegularity s T
  gradientBlowup : GradientBlowup u T
  originBlowup : OriginBlowup u T
  endpoint : EndpointState u T

def Quantitative (s η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ d u T, BlowupExample s ε d u T ∧ T ≤ C * ε ^ (-1 - η)

def Theorem11 : Prop :=
  ∀ s : ℝ, 5/2 < s → ∀ η : ℝ, 0 < η →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ d u T, BlowupExample s ε d u T ∧ (ε ≤ 1 → T ≤ C * ε ^ (-1 - η))

/-- Apply the quantitative construction with min(ε, 1) to cover all ε > 0, including ε > 1. -/
theorem theorem11_of_quantitative
    (h : ∀ s : ℝ, 5/2 < s → ∀ η : ℝ, 0 < η → Quantitative s η) : Theorem11 := by
  intro s hs η hη
  obtain ⟨C, hC, construct⟩ := h s hs η hη
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨d, u, T, hex, lifespan⟩ :=
    construct (min ε 1) (lt_min hε zero_lt_one) (min_le_right ..)
  have hsmall := hex.small.trans_le (ENNReal.ofReal_le_ofReal (min_le_left ε 1))
  refine ⟨d, u, T, { hex with small := hsmall }, ?_⟩
  intro hε₁
  simpa only [min_eq_left hε₁] using lifespan

end ChaplyginBlowup
