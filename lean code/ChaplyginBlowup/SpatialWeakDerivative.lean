import ChaplyginBlowup.Equation
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The genuine spatial weak derivative in a Hilbert-valued (L²) space. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

abbrev SpatialTest (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] :=
  𝓓((⊤ : TopologicalSpace.Opens Space), K)

abbrev HilbertSpatialL2 (K : Type*) [NormedAddCommGroup K] := Lp K 2 (volume : Measure Space)

omit [CompleteSpace K] in
private theorem spatialTest_memLp (φ : SpatialTest K) : MemLp (φ : Space → K) 2 volume :=
  φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

/-- Pass a compact smooth test to its actual (L²) class. -/
def spatialTestL2 : SpatialTest K →ₗ[ℝ] HilbertSpatialL2 K where
  toFun φ := (spatialTest_memLp φ).toLp (φ : Space → K)
  map_add' φ ψ := MemLp.toLp_add (spatialTest_memLp φ) (spatialTest_memLp ψ)
  map_smul' c φ := MemLp.toLp_const_smul c (spatialTest_memLp φ)

omit [CompleteSpace K] in
theorem spatialTestL2_ae (φ : SpatialTest K) :
    (spatialTestL2 φ : Space → K) =ᵐ[volume] φ :=
  MemLp.coeFn_toLp (spatialTest_memLp φ)

omit [CompleteSpace K] in
theorem denseRange_spatialTestL2 : DenseRange (spatialTestL2 (K := K)) := by
  let S := {u : HilbertSpatialL2 K | ∃ g : Space → K, (u : Space → K) =ᵐ[volume] g ∧
    HasCompactSupport g ∧ ContDiff ℝ ∞ g}
  have hD : Dense S := Lp.dense_hasCompactSupport_contDiff (p := 2) ENNReal.ofNat_ne_top
  intro u
  apply closure_mono _ (hD u)
  rintro v ⟨g,hg,hc,hs⟩
  let φ : SpatialTest K := ⟨g,hs,hc,fun _ _ => trivial⟩
  exact ⟨φ,Lp.ext ((spatialTestL2_ae φ).trans hg.symm)⟩

/-- The distributional derivative in the fixed direction, represented
by a genuine square-integrable spatial vector. -/
def IsSpatialWeakDerivative (e : Space) (u w : HilbertSpatialL2 K) : Prop :=
  ∀ φ : SpatialTest K, ⟪w,spatialTestL2 φ⟫ =
    -⟪u,spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)⟫

set_option maxHeartbeats 900000 in
/-- The true weak derivative exists if its distributional pairing is
bounded in the (L²) norm of the test. -/
theorem exists_spatialWeakDerivative_of_bounded_tests (e : Space) (u : HilbertSpatialL2 K)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ φ : SpatialTest K, |⟪u,spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)⟫|
      ≤ C * ‖spatialTestL2 φ‖) :
    ∃ w : HilbertSpatialL2 K, IsSpatialWeakDerivative e u w ∧ ‖w‖ ≤ C := by
  let L := spatialTestL2 (K := K)
  let D := (TestFunction.lineDerivCLM ℝ e : SpatialTest K →L[ℝ] SpatialTest K).toLinearMap
  let l := -((innerSL ℝ u).toLinearMap.comp (L.comp D))
  let f := l.extendOfNorm L
  let w := (toDual ℝ (HilbertSpatialL2 K)).symm f
  have hl (φ : SpatialTest K) : l φ = -⟪u,spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)⟫ := rfl
  have hnorm (φ : SpatialTest K) : ‖l φ‖ ≤ C * ‖L φ‖ := by
    rw [hl, norm_neg, Real.norm_eq_abs]
    exact hb φ
  refine ⟨w,?_,?_⟩
  · intro φ
    calc
      _ = f (L φ) := toDual_symm_apply
      _ = l φ := LinearMap.extendOfNorm_eq denseRange_spatialTestL2 ⟨C,hnorm⟩ φ
      _ = _ := hl φ
  · change ‖(toDual ℝ (HilbertSpatialL2 K)).symm f‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le (f := l) (e := L) denseRange_spatialTestL2 hC hnorm

omit [CompleteSpace K] in
theorem IsSpatialWeakDerivative.unique {e : Space} {u w z : HilbertSpatialL2 K}
    (hw : IsSpatialWeakDerivative e u w) (hz : IsSpatialWeakDerivative e u z) : w = z := by
  apply ext_inner_right ℝ
  intro v
  refine (denseRange_spatialTestL2 (K := K)).induction_on v (isClosed_eq ?_ ?_) ?_
  · exact continuous_const.inner continuous_id
  · exact continuous_const.inner continuous_id
  · exact fun φ => (hw φ).trans (hz φ).symm

end ChaplyginBlowup
