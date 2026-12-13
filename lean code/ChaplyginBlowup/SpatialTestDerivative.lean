import ChaplyginBlowup.SpatialWeakDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The genuine directional derivative of a compact smooth spatial test lies in L². -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

set_option maxHeartbeats 1100000 in
theorem spatialTestL2_hasWeakDerivative (e : Space) (φ : SpatialTest K) :
    IsSpatialWeakDerivative e (spatialTestL2 φ) (spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)) := by
  intro ψ
  let a : SpatialTest K := TestFunction.lineDerivCLM ℝ e φ
  let b : SpatialTest K := TestFunction.lineDerivCLM ℝ e ψ
  let g (x : Space) := ⟪φ x,ψ x⟫
  have hg : ContDiff ℝ ∞ g := φ.contDiff.inner ℝ ψ.contDiff
  have hk : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport
    intro x hx
    apply subset_tsupport
    exact fun h => hx (by simp [g, h])
  have hD : Integrable (fun x => fderiv ℝ g x e) volume :=
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hk.fderiv_apply ℝ e)
  have hZero : ∫ x, fderiv ℝ g x e = 0 := by
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e)
      (f := fun _ : Space => (1:ℝ)) (g := g) (by simp) (by simpa only [one_mul] using hD)
      (by simpa only [one_mul] using hg.continuous.integrable_of_hasCompactSupport hk)
      (fun _ _ => differentiableAt_const _) (fun x _ => hg.differentiable (by simp) x)
    simpa using hh
  have hDer (x : Space) :
      fderiv ℝ g x e = ⟪a x,ψ x⟫ + ⟪φ x,b x⟫ := by
    have hφ := φ.contDiff.differentiable (by simp) x
    have hψ := ψ.contDiff.differentiable (by simp) x
    have h := hφ.hasFDerivAt.inner ℝ hψ.hasFDerivAt
    change HasFDerivAt g _ x at h
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    rw [show a x = fderiv ℝ (φ : Space → K) x e by
        change (TestFunction.lineDerivCLM ℝ e φ : SpatialTest K) x = _
        rw [TestFunction.lineDerivCLM_apply_of_le (by simp),hφ.lineDeriv_eq_fderiv],
      show b x = fderiv ℝ (ψ : Space → K) x e by
        change (TestFunction.lineDerivCLM ℝ e ψ : SpatialTest K) x = _
        rw [TestFunction.lineDerivCLM_apply_of_le (by simp),hψ.lineDeriv_eq_fderiv]]
    exact add_comm _ _
  have hIT (p q : SpatialTest K) : Integrable (fun x => ⟪p x,q x⟫) volume := by
    apply (L2.integrable_inner (𝕜 := ℝ) (spatialTestL2 p) (spatialTestL2 q)).congr
    filter_upwards [spatialTestL2_ae p,spatialTestL2_ae q] with x hx hy
    rw [hx,hy]
  rw [show (fun x => fderiv ℝ g x e) = (fun x => ⟪a x,ψ x⟫ + ⟪φ x,b x⟫) from funext hDer,
    integral_add (hIT a ψ) (hIT φ b)] at hZero
  have hEq (p q : SpatialTest K) : ⟪spatialTestL2 p,spatialTestL2 q⟫ =
      ∫ x, ⟪p x,q x⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [spatialTestL2_ae p,spatialTestL2_ae q] with x hx hy
    rw [hx,hy]
  rw [hEq,hEq]
  exact eq_neg_of_add_eq_zero_left hZero

end ChaplyginBlowup
