import ChaplyginBlowup.Equation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Construct the mass-weighted Helmholtz projection in L²(ρ dx) onto the closed span of gradients of test functions.
The remainder u satisfies div(ρu) = 0 in the weak sense. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Helmholtz

def massMeasure (ρ : Space → ℝ) : Measure Space :=
  volume.withDensity (fun x => ENNReal.ofReal (ρ x))

abbrev Fields (μ : Measure Space) := Lp Space 2 μ

def testGradients (μ : Measure Space) : Set (Fields μ) :=
  {g | ∃ φ : Space → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    (g : Space → Space) =ᵐ[μ] gradient φ}

def gradientSpace (μ : Measure Space) : Submodule ℝ (Fields μ) :=
  (Submodule.span ℝ (testGradients μ)).topologicalClosure

instance (μ : Measure Space) : CompleteSpace (gradientSpace μ) := by
  unfold gradientSpace
  infer_instance

def projection (μ : Measure Space) : Fields μ →L[ℝ] Fields μ :=
  (gradientSpace μ).starProjection

theorem projection_mem {μ : Measure Space} (H : Fields μ) : projection μ H ∈ gradientSpace μ :=
  ((gradientSpace μ).orthogonalProjectionOnto H).property

theorem projection_bound {μ : Measure Space} (H : Fields μ) : ‖projection μ H‖ ≤ ‖H‖ :=
  (gradientSpace μ).norm_starProjection_apply_le H

theorem reflection_isometry {μ : Measure Space} (H : Fields μ) :
    ‖H - (2 : ℝ) • projection μ H‖ = ‖H‖ := by
  rw [norm_sub_rev, two_smul ℝ, ← two_nsmul]
  exact (gradientSpace μ).reflection.norm_map H

theorem gradient_memLp {μ : Measure Space} [IsLocallyFiniteMeasure μ] {φ : Space → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) : MemLp (gradient φ) 2 μ := by
  let R := (InnerProductSpace.toDual ℝ Space).symm
  have hg : Continuous (gradient φ) := R.continuous.comp (hφ.continuous_fderiv (by simp))
  exact hg.memLp_of_hasCompactSupport ((hc.fderiv ℝ).comp_left (g := R) R.map_zero)

/-- The remainder is orthogonal to every gradient of a test function in L²(ρ dx). -/
theorem weak_divergence {ρ : Space → ℝ} (hc : Continuous ρ) (H : Fields (massMeasure ρ))
    {φ : Space → ℝ} (hs : ContDiff ℝ ∞ φ) (hφ : HasCompactSupport φ) :
    ∫ x, ⟪H x - (projection (massMeasure ρ) H) x, gradient φ x⟫ ∂(massMeasure ρ) = 0 := by
  let μ := massMeasure ρ
  let : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hc
  let htest := gradient_memLp (μ := μ) hs hφ
  let g : Fields μ := htest.toLp (gradient φ)
  have hg : g ∈ gradientSpace μ := (Submodule.span ℝ (testGradients μ)).le_topologicalClosure
    (Submodule.subset_span ⟨φ,hs,hφ,htest.coeFn_toLp⟩)
  have he := (Submodule.mem_orthogonal' (gradientSpace μ) _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := gradientSpace μ) H) g hg
  change ⟪H - projection μ H, g⟫ = 0 at he
  rw [MeasureTheory.L2.inner_def] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [Lp.coeFn_sub H (projection μ H), htest.coeFn_toLp] with x hx hx'
  simp only [Pi.sub_apply] at hx
  rw [hx, hx']

end ChaplyginBlowup.Helmholtz
