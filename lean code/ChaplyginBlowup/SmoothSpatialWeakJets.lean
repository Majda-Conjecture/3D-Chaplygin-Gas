import ChaplyginBlowup.SpatialWeakDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! True differentiable spatial fields identify the weak derivatives
of their square-integrable representatives. -/

noncomputable section

open Filter MeasureTheory InnerProductSpace
open scoped Distributions RealInnerProductSpace

namespace ChaplyginBlowup

set_option maxHeartbeats 5900000 in
theorem spatialWeakDerivative_of_differentiable_ae {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {f : Space → K} (hf : Differentiable ℝ f) (e : Space) {u d : HilbertSpatialL2 K}
    (hu : (u : Space → K) =ᵐ[volume] f)
    (hd : (d : Space → K) =ᵐ[volume] fun x => fderiv ℝ f x e) :
    IsSpatialWeakDerivative e u d := by
  intro φ
  let g : Space → K := φ
  let g₁ := spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)
  have hg₁ : (g₁ : Space → K) =ᵐ[volume] fun x => fderiv ℝ g x e := by
    refine (spatialTestL2_ae _).trans (Eventually.of_forall fun x => ?_)
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
    exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  have h₀ : (fun x => ⟪u x,spatialTestL2 φ x⟫_ℝ) =ᵐ[volume] fun x => ⟪f x,g x⟫_ℝ :=
    (hu.and (spatialTestL2_ae φ)).mono fun _ h => congrArg₂ (inner ℝ) h.1 h.2
  have h₁ : (fun x => ⟪d x,spatialTestL2 φ x⟫_ℝ) =ᵐ[volume]
      fun x => ⟪fderiv ℝ f x e,g x⟫_ℝ :=
    (hd.and (spatialTestL2_ae φ)).mono fun _ h => congrArg₂ (inner ℝ) h.1 h.2
  have h₂ : (fun x => ⟪u x,g₁ x⟫_ℝ) =ᵐ[volume] fun x => ⟪f x,fderiv ℝ g x e⟫_ℝ :=
    (hu.and hg₁).mono fun _ h => congrArg₂ (inner ℝ) h.1 h.2
  have hI := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (v := e) (B := innerSL ℝ)
    ((L2.integrable_inner d (spatialTestL2 φ)).congr h₁)
    ((L2.integrable_inner u g₁).congr h₂) ((L2.integrable_inner u (spatialTestL2 φ)).congr h₀)
    (fun x _ => hf x) (fun x _ => φ.contDiff.differentiable (by simp) x)
  change ⟪d,spatialTestL2 φ⟫_ℝ = -⟪u,g₁⟫_ℝ
  rw [L2.inner_def,L2.inner_def,integral_congr_ae h₁,integral_congr_ae h₂]
  change (∫ x, ⟪f x,fderiv ℝ g x e⟫_ℝ) = -(∫ x, ⟪fderiv ℝ f x e,g x⟫_ℝ) at hI
  linarith only [hI]

end ChaplyginBlowup
