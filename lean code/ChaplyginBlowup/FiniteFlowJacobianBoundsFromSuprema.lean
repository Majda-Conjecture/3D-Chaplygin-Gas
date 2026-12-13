import ChaplyginBlowup.CompleteFlowSpatialBound
import ChaplyginBlowup.ClosedSlabResidualEnvelope

/-! The original forward and inverse flow parameter bounds both Jacobians
at the actual label. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

private theorem fderiv_norm_le_of_spatial_essSup {g : Space → Space} {K : ℝ}
    (hg : ContDiff ℝ ∞ g) (hK : 0 ≤ K)
    (hBound : eLpNorm (fderiv ℝ g) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K) :
    ∀ x, ‖fderiv ℝ g x‖ ≤ K := by
  rw [eLpNorm_exponent_top] at hBound
  have hAe : (fun x => max ‖fderiv ℝ g x‖ K) =ᵐ[(volume : Measure Space)] fun _ => K := by
    apply (enorm_ae_le_eLpNormEssSup (fderiv ℝ g) volume).mono
    intro x hx
    apply max_eq_right
    simpa only [toReal_enorm,ENNReal.toReal_ofReal hK] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx.trans hBound)
  have hEq := Measure.eq_of_ae_eq hAe ((hg.continuous_fderiv (by simp)).norm.max continuous_const)
    continuous_const
  exact fun x => max_eq_right_iff.mp (congrFun hEq x)

/-- The inverse Jacobian at a label is the derivative of the actual
inverse map at the corresponding physical point. -/
theorem inverseFlowJacobian_eq_fderiv_symm (Φ : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space)
    (hForward : Differentiable ℝ (Φ t : Space → Space))
    (hBackward : Differentiable ℝ ((Φ t).symm : Space → Space)) :
    let X (z : SpaceTime) := Φ z.1 z.2
    inverseFlowJacobian X (t,x) = fderiv ℝ ((Φ t).symm : Space → Space) (Φ t x) := by
  intro X
  let F := fderiv ℝ (Φ t : Space → Space) x
  let G := fderiv ℝ ((Φ t).symm : Space → Space) (Φ t x)
  have hf := (hForward x).hasFDerivAt
  have hg := (hBackward (Φ t x)).hasFDerivAt
  have hGF : G*F = 1 := by
    have h := hg.comp x hf
    rw [show ((Φ t).symm : Space → Space) ∘ (Φ t : Space → Space) = id from
      funext (Φ t).symm_apply_apply] at h
    exact h.unique (hasFDerivAt_id _)
  have hFG : F*G = 1 := by
    have h := ((hForward ((Φ t).symm (Φ t x))).hasFDerivAt).comp (Φ t x) hg
    rw [show (Φ t : Space → Space) ∘ ((Φ t).symm : Space → Space) = id from
      funext (Φ t).apply_symm_apply] at h
    have heq : fderiv ℝ (Φ t : Space → Space) ((Φ t).symm (Φ t x))*G = 1 :=
      h.unique (hasFDerivAt_id _)
    simpa only [Homeomorph.symm_apply_apply] using heq
  have hUnit : IsUnit F := ⟨⟨F,G,hFG,hGF⟩,rfl⟩
  change Ring.inverse F = G
  calc
    Ring.inverse F = Ring.inverse F*(F*G) := by rw [hFG,mul_one]
    _ = G := Ring.inverse_mul_cancel_left F G hUnit

/-- The essential suprema in the manuscript are taken for the genuine
forward and backward maps in physical coordinates. The inverse Jacobian
in the estimate is evaluated at the same label as the forward one. -/
theorem flowJacobian_bounds_of_forward_inverse_essSup {T K : ℝ} (hK : 0 ≤ K)
    (Φ : ℝ → Space ≃ₜ Space)
    (hF : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (Φ t : Space → Space))
    (hG : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ ((Φ t).symm : Space → Space))
    (hKF : ∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ (Φ t : Space → Space)) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal K)
    (hKG : ∀ t : Icc (0:ℝ) T, eLpNorm (fderiv ℝ ((Φ t).symm : Space → Space)) ⊤
      (volume : Measure Space) ≤ ENNReal.ofReal K) :
    let X (z : SpaceTime) := Φ z.1 z.2
    ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
      ‖velocityJacobian X z‖ ≤ K ∧ ‖inverseFlowJacobian X z‖ ≤ K := by
  intro X z hz
  let t : Icc (0:ℝ) T := ⟨z.1,hz.1⟩
  refine ⟨fderiv_norm_le_of_spatial_essSup (hF t) hK (hKF t) z.2,?_⟩
  have hInv := inverseFlowJacobian_eq_fderiv_symm Φ (t:ℝ) z.2
    ((hF t).differentiable (by simp)) ((hG t).differentiable (by simp))
  exact (congrArg norm hInv).le.trans (fderiv_norm_le_of_spatial_essSup (hG t) hK (hKG t) (Φ t z.2))

/-- Pointwise bounds in the particle labels supply the two physical
essential suprema defining the low flow parameter. -/
theorem forward_inverse_essSup_of_flowJacobian_bounds {T K : ℝ} (Φ : ℝ → Space ≃ₜ Space)
    (hF : ∀ t : Icc (0:ℝ) T, Differentiable ℝ (Φ t : Space → Space))
    (hG : ∀ t : Icc (0:ℝ) T, Differentiable ℝ ((Φ t).symm : Space → Space)) :
    let X (z : SpaceTime) := Φ z.1 z.2
    (∀ (t : Icc (0:ℝ) T) a, ‖velocityJacobian X (t,a)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,a)‖ ≤ K) →
    ∀ t : Icc (0:ℝ) T,
      eLpNorm (fderiv ℝ (Φ t : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K ∧
      eLpNorm (fderiv ℝ ((Φ t).symm : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K := by
  intro X hBounds t
  refine ⟨eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => (hBounds t x).1),?_⟩
  apply eLpNormEssSup_le_of_ae_bound
  apply Eventually.of_forall
  intro x
  have h := inverseFlowJacobian_eq_fderiv_symm Φ (t:ℝ) ((Φ t).symm x) (hF t) (hG t)
  rw [(Φ t).apply_symm_apply] at h
  exact (congrArg norm h).symm.le.trans (hBounds t ((Φ t).symm x)).2

end ChaplyginBlowup.Acoustic
