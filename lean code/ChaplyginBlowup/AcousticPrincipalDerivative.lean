import ChaplyginBlowup.AcousticSymmetricCoefficient
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The exact first derivative and operator bound of the acoustic principal matrices. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem acousticPrincipal_fderiv (e : Space) {c : E → ℝ} {v : E → Space} {x : E}
    (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x) (d : E) :
    fderiv ℝ (fun y => acousticPrincipal e (c y) (v y)) x d =
      acousticPrincipal e (fderiv ℝ c x d) (fderiv ℝ v x d) := by
  let L : Space →L[ℝ] ℝ := (innerSL ℝ (E := Space)).flip e
  have hV := L.hasFDerivAt.comp x hv.hasFDerivAt
  change HasFDerivAt (fun y => ⟪v y,e⟫) (L.comp (fderiv ℝ v x)) x at hV
  have hA := (hV.neg.smul_const (ContinuousLinearMap.id ℝ AcousticFibre)).add
    (hc.hasFDerivAt.smul_const (acousticExchange e))
  change HasFDerivAt (fun y => acousticPrincipal e (c y) (v y)) _ x at hA
  rw [hA.fderiv]
  change -(L (fderiv ℝ v x d)) • ContinuousLinearMap.id ℝ AcousticFibre +
    fderiv ℝ c x d • acousticExchange e = _
  rfl

theorem acousticPrincipal_fderiv_norm_le (e : Space) {c : E → ℝ} {v : E → Space} {x : E}
    (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x)
    {Kc Kv : ℝ} (hKc : ‖fderiv ℝ c x‖ ≤ Kc) (hKv : ‖fderiv ℝ v x‖ ≤ Kv) :
    ‖fderiv ℝ (fun y => acousticPrincipal e (c y) (v y)) x‖ ≤ (Kv+Kc)*‖e‖ := by
  have hc₀ : 0 ≤ Kc := (norm_nonneg _).trans hKc
  have hv₀ : 0 ≤ Kv := (norm_nonneg _).trans hKv
  apply opNorm_le_bound _ (mul_nonneg (add_nonneg hv₀ hc₀) (norm_nonneg e))
  intro d
  rw [acousticPrincipal_fderiv e hc hv d]
  have hvc : ‖fderiv ℝ v x d‖ + |fderiv ℝ c x d| ≤ (Kv+Kc)*‖d‖ := by
    rw [← Real.norm_eq_abs,add_mul]
    exact add_le_add ((fderiv ℝ v x).le_of_opNorm_le hKv d)
      ((fderiv ℝ c x).le_of_opNorm_le hKc d)
  calc
    _ ≤ (‖fderiv ℝ v x d‖ + |fderiv ℝ c x d|)*‖e‖ :=
      acousticPrincipal_norm_le e (fderiv ℝ c x d) (fderiv ℝ v x d)
    _ ≤ ((Kv+Kc)*‖d‖)*‖e‖ := mul_le_mul_of_nonneg_right hvc (norm_nonneg _)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
