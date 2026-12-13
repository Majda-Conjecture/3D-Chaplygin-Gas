import ChaplyginBlowup.AcousticPhysicalTestPath
import ChaplyginBlowup.AcousticPotentialDifference
import ChaplyginBlowup.SpatialGradientAssembly

/-! The vector test ∇φ has its actual weak spatial derivatives and
its actual divergence Δφ. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Newtonian Helmholtz

def laplacianTestL2 (φ : ScalarTest) : ScalarL2 :=
  ((laplacianTest φ).continuous.memLp_of_hasCompactSupport (p := 2)
    (laplacianTest φ).hasCompactSupport).toLp (laplacianTest φ)

theorem laplacianTestL2_ae (φ : ScalarTest) : laplacianTestL2 φ =ᵐ[volume] laplacianTest φ :=
  MemLp.coeFn_toLp _

set_option maxHeartbeats 3200000 in
theorem exists_laplacian_test_derivatives (φ : ScalarTest) :
    ∃ d : Fin 3 → ChaplyginBlowup.TimeSobolev.SpatialL2, (∀ i, IsSpatialWeakDerivative (axis i) (testGradient volume φ) (d i)) ∧
      (∑ i, spatialComponent i (d i)) = laplacianTestL2 φ := by
  let g := gradient (φ : Space → ℝ)
  have hg : ContDiff ℝ ∞ g := smooth_gradient φ.contDiff
  have hG : HasCompactSupport g :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left (g := (toDual ℝ Space).symm) (map_zero _)
  let b (i : Fin 3) (x : Space) := fderiv ℝ g x (axis i)
  have hm (i : Fin 3) : MemLp (b i) 2 (volume : Measure Space) :=
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hG.fderiv_apply ℝ (axis i))
  let d (i : Fin 3) := (hm i).toLp (b i)
  have hDir (i : Fin 3) :
      IsSpatialWeakDerivative (axis i) (testGradient volume φ) (d i) :=
    compact_spatialTest_derivative hg hG i (testGradient_ae volume φ) (hm i).coeFn_toLp
  have hX (i : Fin 3) (x : Space) : b i x i = coordinateTest (coordinateTest φ i) i x := by
    let L : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have h := (L.hasFDerivAt.comp x ((hg.differentiable (by simp) x).hasFDerivAt)).fderiv
    have hEq : L ∘ g = (coordinateTest φ i : Space → ℝ) := funext fun y => (coord_eq_grad φ i y).symm
    rw [hEq] at h
    change L (fderiv ℝ g x (axis i)) = fderiv ℝ (coordinateTest φ i : Space → ℝ) x (axis i)
    rw [h] <;> rfl
  have hA (i : Fin 3) :
      (spatialComponent i (d i) : Space → ℝ) =ᵐ[volume] coordinateTest (coordinateTest φ i) i := by
    filter_upwards [spatialComponent_ae i (d i),(hm i).coeFn_toLp] with x h₁ h₂
    change d i x = b i x at h₂
    rw [h₁,h₂,hX]
  refine ⟨d,hDir,?_⟩
  apply Lp.ext
  simp only [Fin.sum_univ_three]
  filter_upwards [hA 0,hA 1,hA 2,laplacianTestL2_ae φ,
    Lp.coeFn_add (spatialComponent 0 (d 0)) (spatialComponent 1 (d 1)),
    Lp.coeFn_add (spatialComponent 0 (d 0) + spatialComponent 1 (d 1))
      (spatialComponent 2 (d 2))] with x h₀ h₁ h₂ hL h01 h012
  rw [h012,Pi.add_apply,h01,Pi.add_apply,h₀,h₁,h₂,hL]
  simp only [laplacianTest,Fin.sum_univ_three] <;> rfl

theorem scalarL2_inner_laplacianTest (f : ScalarL2) (φ : ScalarTest) :
    ⟪f,laplacianTestL2 φ⟫ = ∫ x, f x * laplacianTest φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [laplacianTestL2_ae φ] with x hx
  simp [hx,mul_comm]

end ChaplyginBlowup.Acoustic
