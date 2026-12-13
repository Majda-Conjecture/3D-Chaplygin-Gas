import ChaplyginBlowup.ManuscriptNewtonGeometryVariation

/-! Pointwise bounds on the mass and signed curvature changes of the same
physical Newton trial, before taking spatial and temporal suprema. -/

noncomputable section

open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

/-- The positive lower bound on both sound states controls the two actual
denominators in the mass-residual increment. -/
theorem abs_relativeMassResidual_invSound_add_sub_le {c s : SpaceTime → ℝ}
    {v w : SpaceTime → Space} {z : SpaceTime} {d : ℝ} (hd : 0 < d)
    (hc : DifferentiableAt ℝ c z) (hs : DifferentiableAt ℝ s z)
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z)
    (hc₀ : d ≤ c z) (hnew : d ≤ (c+s) z) :
    |relativeMassResidual (fun y => ((c+s) y)⁻¹) (v+w) z -
      relativeMassResidual (fun y => (c y)⁻¹) v z| ≤
      |spatialDivergence w z|+
        (|materialDerivative (v+w) s z|+‖fderiv ℝ c z‖*‖w z‖)/d+
        |s z| * |materialDerivative v c z| / d^2 := by
  have hcpos := hd.trans_le hc₀
  have hpos := hd.trans_le hnew
  rw [relativeMassResidual_invSound_add_sub hc hs hv hw hcpos.ne' hpos.ne']
  have hu : |fderiv ℝ c z (0,w z)| ≤ ‖fderiv ℝ c z‖*‖w z‖ := by
    rw [← Real.norm_eq_abs]
    simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg (w z))] using
      (fderiv ℝ c z).le_opNorm (0,w z)
  have hlinear :
      |(materialDerivative (v+w) s z+fderiv ℝ c z (0,w z))/(c+s) z| ≤
        (|materialDerivative (v+w) s z|+‖fderiv ℝ c z‖*‖w z‖)/d := by
    rw [abs_div,abs_of_pos hpos]
    have hsum : |materialDerivative (v+w) s z+fderiv ℝ c z (0,w z)| ≤
        |materialDerivative (v+w) s z|+‖fderiv ℝ c z‖*‖w z‖ :=
      (abs_add_le _ _).trans (add_le_add le_rfl hu)
    exact (div_le_div_of_nonneg_right hsum hpos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hd hnew)
  have hdprod : d^2 ≤ c z*(c+s) z := by
    rw [pow_two]
    exact mul_le_mul hc₀ hnew hd.le hcpos.le
  have hreciprocal :
      |(s z/(c z*(c+s) z))*materialDerivative v c z| ≤ |s z| * |materialDerivative v c z| / d^2 := by
    rw [abs_mul,abs_div,abs_of_pos (mul_pos hcpos hpos),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdprod
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl hlinear)) hreciprocal)

/-- The low derivative caps in the curvature estimate contain the
transport of the perturbation Jacobian and the derivative of the base
Jacobian along the perturbation velocity. -/
theorem norm_jacobiCurvature_invSound_add_sub_le {c s : SpaceTime → ℝ} {v w : SpaceTime → Space}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (hc : ContDiff ℝ 2 c) (hs : ContDiff ℝ 2 s)
    {z : SpaceTime} (hc₀ : c z ≠ 0) (hnew : (c+s) z ≠ 0) :
    let A := velocityJacobian v z
    let B := velocityJacobian w z
    let γ := relativeMassResidual (fun y => (c y)⁻¹) v z
    let Γ := relativeMassResidual (fun y => ((c+s) y)⁻¹) (v+w) z
    ‖jacobiCurvature (fun y => ((c+s) y)⁻¹) (v+w) z -
      jacobiCurvature (fun y => (c y)⁻¹) v z‖ ≤
      |Γ-γ| * (‖A‖+‖B‖)+|γ| * ‖B‖+‖materialDerivative (v+w) (velocityJacobian w) z‖+
        ‖fderiv ℝ (velocityJacobian v) z‖*‖w z‖+‖A‖*‖B‖+‖B‖*‖A‖+‖B‖^2 := by
  intro A B γ Γ
  have hCurv := jacobiCurvature_invSound_add_sub hv hw hc hs hc₀ hnew
  change _ = (Γ-γ) • (A+B)+γ • B-materialDerivative (v+w) (velocityJacobian w) z-
    fderiv ℝ (velocityJacobian v) z (0,w z)-A*B-B*A-B*B at hCurv
  rw [hCurv]
  have hγ : ‖(Γ-γ) • (A+B)‖ ≤ |Γ-γ| * (‖A‖+‖B‖) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
  have hγb : ‖γ • B‖ = |γ| * ‖B‖ := by rw [norm_smul,Real.norm_eq_abs]
  have hDa : ‖fderiv ℝ (velocityJacobian v) z (0,w z)‖ ≤ ‖fderiv ℝ (velocityJacobian v) z‖*‖w z‖ := by
    simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg (w z))] using
      (fderiv ℝ (velocityJacobian v) z).le_opNorm (0,w z)
  rw [pow_two]
  calc
    _ ≤ ‖(Γ-γ) • (A+B)‖+‖γ • B‖+‖materialDerivative (v+w) (velocityJacobian w) z‖+
          ‖fderiv ℝ (velocityJacobian v) z (0,w z)‖+‖A*B‖+‖B*A‖+‖B*B‖ := by
        apply (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        apply (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        apply (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        apply (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        apply (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ _ := by
      rw [hγb]
      exact add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add (add_le_add hγ le_rfl) le_rfl) hDa)
        (norm_mul_le _ _)) (norm_mul_le _ _)) (norm_mul_le _ _)

end ChaplyginBlowup.Acoustic
