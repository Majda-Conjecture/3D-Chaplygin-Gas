import ChaplyginBlowup.AcousticOriginalResidualIdentity
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity

/-! The mass and curvature increments in the low-order neighborhood use
the actual off-shell residual and only two joint derivatives. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

private theorem materialDerivative_add_field {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v w : SpaceTime → Space)
    {u r : SpaceTime → E} {z : SpaceTime} (hu : DifferentiableAt ℝ u z)
    (hr : DifferentiableAt ℝ r z) :
    materialDerivative (v+w) (u+r) z = materialDerivative v u z+
      materialDerivative (v+w) r z+fderiv ℝ u z (0,w z) := by
  unfold materialDerivative
  simp only [fderiv_add hu hr, add_apply, Pi.add_apply]
  rw [show ((1,v z+w z):SpaceTime) = (1,v z)+(0,w z) by simp, map_add]
  abel

/-- Vary the relative mass residual using the trial sound denominator. -/
theorem relativeMassResidual_invSound_add_sub {c s : SpaceTime → ℝ}
    {v w : SpaceTime → Space} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (hs : DifferentiableAt ℝ s z)
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z)
    (hc₀ : c z ≠ 0) (hnew : (c+s) z ≠ 0) :
    relativeMassResidual (fun y => ((c+s) y)⁻¹) (v+w) z -
      relativeMassResidual (fun y => (c y)⁻¹) v z =
      spatialDivergence w z -
        (materialDerivative (v+w) s z+fderiv ℝ c z (0,w z))/(c+s) z+
        (s z/(c z*(c+s) z))*materialDerivative v c z := by
  have hDiv : spatialDivergence (v+w) z = spatialDivergence v z+spatialDivergence w z :=
    spatialDivergence_add hv hw
  rw [relativeMassResidual_inv_sound_of_ne_zero hnew,relativeMassResidual_inv_sound_of_ne_zero hc₀,
    hDiv,materialDerivative_add_field v w hc hs]
  change c z+s z ≠ 0 at hnew
  change _ + _ - (_+_+_)/(c z+s z) - (_-_/c z) =
    _ - (_+_)/(c z+s z) + (s z/(c z*(c z+s z)))*_
  field_simp [hc₀,hnew]
  ring

private theorem velocityJacobian_add_at {v w : SpaceTime → Space} {z : SpaceTime}
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    velocityJacobian (v+w) z = velocityJacobian v z+velocityJacobian w z := by
  apply ContinuousLinearMap.ext
  intro p
  rw [velocityJacobian_apply (hv.add hw),add_apply,velocityJacobian_apply hv,velocityJacobian_apply hw]
  simp only [directional,fderiv_add hv hw,add_apply]

/-- The actual Jacobi coefficient changes by the mass increment, the
transported velocity-Jacobian increment and all three quadratic terms. -/
theorem jacobiCurvature_invSound_add_sub {c s : SpaceTime → ℝ} {v w : SpaceTime → Space}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (hc : ContDiff ℝ 2 c) (hs : ContDiff ℝ 2 s)
    {z : SpaceTime} (hc₀ : c z ≠ 0) (hnew : (c+s) z ≠ 0) :
    let A := velocityJacobian v z
    let B := velocityJacobian w z
    let γ := relativeMassResidual (fun y => (c y)⁻¹) v z
    let Γ := relativeMassResidual (fun y => ((c+s) y)⁻¹) (v+w) z
    jacobiCurvature (fun y => ((c+s) y)⁻¹) (v+w) z -
      jacobiCurvature (fun y => (c y)⁻¹) v z =
      (Γ-γ) • (A+B)+γ • B-materialDerivative (v+w) (velocityJacobian w) z-
        fderiv ℝ (velocityJacobian v) z (0,w z)-A*B-B*A-B*B := by
  intro A B γ Γ
  let hv₁ := hv.contDiffOn (s := (univ : Set SpaceTime))
  let hw₁ := hw.contDiffOn (s := (univ : Set SpaceTime))
  have hAv : DifferentiableAt ℝ (velocityJacobian v) z :=
    ((velocityJacobian_contDiffOn_one_of_two isOpen_univ hv₁).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ z))).differentiableAt one_ne_zero
  have hBw : DifferentiableAt ℝ (velocityJacobian w) z :=
    ((velocityJacobian_contDiffOn_one_of_two isOpen_univ hw₁).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ z))).differentiableAt one_ne_zero
  have hJac : velocityJacobian (v+w) = velocityJacobian v+velocityJacobian w :=
    funext fun y => velocityJacobian_add_at (hv.differentiable (by norm_num) y)
      (hw.differentiable (by norm_num) y)
  have hCurv (a : SpaceTime → ℝ) (u : SpaceTime → Space) (ha : ContDiff ℝ 2 a)
      (hu : ContDiff ℝ 2 u) (ha₀ : a z ≠ 0) :
      jacobiCurvature (fun y => (a y)⁻¹) u z =
        relativeMassResidual (fun y => (a y)⁻¹) u z • velocityJacobian u z -
        (materialDerivative u (velocityJacobian u) z+velocityJacobian u z*velocityJacobian u z) := by
    let O := {x | a x ≠ 0}
    have hO : IsOpen O := isOpen_ne_fun ha.continuous continuous_const
    have hρ : ContDiffOn ℝ 2 (fun y => (a y)⁻¹) O := ha.contDiffOn.inv fun _ hy => hy
    exact jacobiCurvature_eq_materialDerivative_of_contDiffTwo hO hu.contDiffOn hρ
      (fun _ hy => inv_ne_zero hy) (show z ∈ O from ha₀)
  rw [hCurv (c+s) (v+w) (hc.add hs) (hv.add hw) hnew,hCurv c v hc hv hc₀,hJac,
    materialDerivative_add_field v w hAv hBw]
  change Γ • (A+B)-(materialDerivative v (velocityJacobian v) z+
    materialDerivative (v+w) (velocityJacobian w) z+fderiv ℝ (velocityJacobian v) z (0,w z)+
    (A+B)*(A+B))-(γ • A-(materialDerivative v (velocityJacobian v) z+A*A)) = _
  simp only [sub_smul,smul_add,add_mul,mul_add]
  abel

/-- A norm bound on the physical curvature increment gives the one-sided
increment used in the coercivity inequality. -/
theorem effectiveJacobiCurvature_add_margin {ρ₀ ρ : SpaceTime → ℝ} {v₀ v : SpaceTime → Space}
    {z : SpaceTime} {K δ : ℝ}
    (h₀ : ∀ q : Space, ⟪effectiveJacobiCurvature ρ₀ v₀ z q,q⟫ ≤ K*‖q‖^2)
    (hδ : ‖jacobiCurvature ρ v z-jacobiCurvature ρ₀ v₀ z‖ ≤ δ) (q : Space) :
    ⟪effectiveJacobiCurvature ρ v z q,q⟫ ≤ (K+δ)*‖q‖^2 := by
  let A := jacobiCurvature ρ v z
  let B := jacobiCurvature ρ₀ v₀ z
  rw [← jacobiCurvature_quadratic_eq]
  have hBase : ⟪B q,q⟫ ≤ K*‖q‖^2 := by simpa only [B,jacobiCurvature_quadratic_eq] using h₀ q
  have hInc : ⟪(A-B) q,q⟫ ≤ δ*‖q‖^2 := calc
    _ ≤ ‖(A-B) q‖*‖q‖ := real_inner_le_norm _ _
    _ ≤ (δ*‖q‖)*‖q‖ :=
      mul_le_mul_of_nonneg_right (((A-B).le_opNorm q).trans
        (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring
  change ⟪A q,q⟫ ≤ _
  rw [sub_apply,inner_sub_left] at hInc
  rw [add_mul]
  linarith only [hInc,hBase]

end ChaplyginBlowup.Acoustic
