import ChaplyginBlowup.RayFromParticleFlow
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The moving transverse projection used by the short history comparison
path. Its derivative is controlled by the actual velocity gradient, without
an inverse lower bound for the magnitude of the ray. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

/-- The transverse projector when `d` is a unit normal. -/
def movingPlaneProjection (d : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space - (toSpanSingleton ℝ d).comp (innerSL ℝ d)

theorem movingPlaneProjection_apply (d Y : Space) :
    movingPlaneProjection d Y = Y - ⟪d, Y⟫ • d := rfl

theorem movingPlaneProjection_norm_le {d : Space} (hd : ‖d‖ = 1) (Y : Space) :
    ‖movingPlaneProjection d Y‖ ≤ ‖Y‖ := by
  have hEq : movingPlaneProjection d Y = (ℝ ∙ d)ᗮ.starProjection Y := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hd]
    rfl
  rw [hEq]
  exact Submodule.norm_starProjection_apply_le _ _

theorem movingPlaneProjection_tangent {d : Space} (hd : ‖d‖ = 1) (Y : Space) :
    ⟪d, movingPlaneProjection d Y⟫ = 0 := by
  rw [movingPlaneProjection_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hd, one_pow, mul_one, sub_self]

theorem movingPlaneProjection_eq_self {d Y : Space} (hY : ⟪d, Y⟫ = 0) :
    movingPlaneProjection d Y = Y := by
  rw [movingPlaneProjection_apply, hY, zero_smul, sub_zero]

theorem normalized_movingPlaneProjection_tangent {m : Space} (hm : m ≠ 0) (Y : Space) :
    ⟪m, movingPlaneProjection (NormedSpace.normalize m) Y⟫ = 0 := by
  calc
    _ = ⟪‖m‖ • NormedSpace.normalize m, movingPlaneProjection (NormedSpace.normalize m) Y⟫ :=
      congrArg (fun x : Space => ⟪x, movingPlaneProjection (NormedSpace.normalize m) Y⟫)
        (NormedSpace.norm_smul_normalize m).symm
    _ = 0 := by
      rw [real_inner_smul_left, movingPlaneProjection_tangent (NormedSpace.norm_normalize hm), mul_zero]

theorem normalized_movingPlaneProjection_eq_self {m Y : Space} (hY : ⟪m, Y⟫ = 0) :
    movingPlaneProjection (NormedSpace.normalize m) Y = Y := by
  apply movingPlaneProjection_eq_self
  rw [NormedSpace.normalize, real_inner_smul_left, hY, mul_zero]

/-- Normalizing a genuine ray removes its scalar growth, leaving the
orthogonal projection of its actual adjoint velocity gradient. -/
theorem normalized_ray_hasDerivAt {m : ℝ → Space} {M : Space →L[ℝ] Space} {t : ℝ}
    (hm : HasDerivAt m (-(M.adjoint (m t))) t) (hn : m t ≠ 0) :
    HasDerivAt (fun s => NormedSpace.normalize (m s))
      (-(movingPlaneProjection (NormedSpace.normalize (m t))
        (M.adjoint (NormedSpace.normalize (m t))))) t := by
  have hNorm : ‖m t‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hSq : ‖m t‖^2 ≠ 0 := pow_ne_zero _ hNorm
  have hN := hm.norm_sq.sqrt hSq
  simp only [Real.sqrt_sq (norm_nonneg _)] at hN
  have h := (hN.inv hNorm).smul hm
  apply h.congr_deriv
  simp only [movingPlaneProjection_apply, NormedSpace.normalize, map_smul,
    real_inner_smul_left, inner_neg_right,
    smul_sub, smul_neg, smul_smul, neg_sub, add_comm]
  have hCoeff : -(2*(-⟪m t, M.adjoint (m t)⟫)/(2*‖m t‖))/‖m t‖^2 =
      ‖m t‖⁻¹ * (‖m t‖⁻¹ * ⟪m t, M.adjoint (m t)⟫ * ‖m t‖⁻¹) := by
    field_simp [hNorm]
  rw [hCoeff]
  module

theorem normalized_ray_derivative_norm_le (M : Space →L[ℝ] Space)
    {m : Space} (hm : m ≠ 0) :
    ‖-(movingPlaneProjection (NormedSpace.normalize m)
      (M.adjoint (NormedSpace.normalize m)))‖ ≤ ‖M‖ := by
  rw [norm_neg]
  calc
    _ ≤ ‖M.adjoint (NormedSpace.normalize m)‖ :=
      movingPlaneProjection_norm_le (NormedSpace.norm_normalize hm) _
    _ ≤ ‖M.adjoint‖ * ‖NormedSpace.normalize m‖ := M.adjoint.le_opNorm _
    _ = ‖M‖ := by rw [NormedSpace.norm_normalize hm, mul_one, LinearIsometryEquiv.norm_map]

theorem movingPlaneProjection_hasDerivAt {d : ℝ → Space} {dd : Space} {t : ℝ}
    (hd : HasDerivAt d dd t) (Y : Space) :
    HasDerivAt (fun s => movingPlaneProjection (d s) Y)
      (-(⟪dd, Y⟫ • d t + ⟪d t, Y⟫ • dd)) t := by
  have hY : HasDerivAt (fun _ : ℝ => Y) (0 : Space) t := hasDerivAt_const t Y
  have hI : HasDerivAt (fun s => ⟪d s, Y⟫) ⟪dd, Y⟫ t := by
    simpa only [inner_zero_right, zero_add] using hd.inner ℝ hY
  have hS : HasDerivAt (fun s => ⟪d s, Y⟫ • d s)
      (⟪d t, Y⟫ • dd + ⟪dd, Y⟫ • d t) t := hI.smul hd
  apply (hY.sub hS).congr_deriv
  rw [zero_sub, add_comm]

theorem movingPlaneProjection_derivative_norm_le {d dd : Space} (hd : ‖d‖ = 1)
    (Y : Space) : ‖-(⟪dd, Y⟫ • d + ⟪d, Y⟫ • dd)‖ ≤ 2*‖dd‖*‖Y‖ := by
  rw [norm_neg]
  calc
    _ ≤ ‖⟪dd, Y⟫ • d‖ + ‖⟪d, Y⟫ • dd‖ := norm_add_le _ _
    _ = |⟪dd, Y⟫| + |⟪d, Y⟫| * ‖dd‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hd, mul_one]
    _ ≤ ‖dd‖*‖Y‖ + ‖Y‖*‖dd‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right
        (by simpa only [hd, one_mul] using abs_real_inner_le_norm d Y) (norm_nonneg _))
    _ = _ := by ring

/-- The projection onto the actual ray's moving transverse plane has
derivative at most twice the physical velocity-gradient norm. -/
theorem ray_movingPlaneProjection_derivative_bound {m : ℝ → Space}
    {M : Space →L[ℝ] Space} {t : ℝ}
    (hm : HasDerivAt m (-(M.adjoint (m t))) t) (hn : m t ≠ 0) (Y : Space) :
    ∃ V : Space, HasDerivAt
      (fun s => movingPlaneProjection (NormedSpace.normalize (m s)) Y) V t ∧
      ‖V‖ ≤ 2*‖M‖*‖Y‖ := by
  let d := NormedSpace.normalize (m t)
  let dd := -(movingPlaneProjection d (M.adjoint d))
  refine ⟨-(⟪dd, Y⟫ • d+⟪d, Y⟫ • dd),
    movingPlaneProjection_hasDerivAt (normalized_ray_hasDerivAt hm hn) Y, ?_⟩
  exact (movingPlaneProjection_derivative_norm_le (NormedSpace.norm_normalize hn) Y).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (normalized_ray_derivative_norm_le M hn) (by norm_num))
      (norm_nonneg Y))

end ChaplyginBlowup.Ray

namespace ChaplyginBlowup.Acoustic

open scoped ContDiff

/-- The short comparison path's projection bound on the actual initialized
particle flow. The right side uses only its physical velocity gradient. -/
theorem particleFlow_transverseProjection_derivative_bound {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U) {X v : SpaceTime → Space}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a) {T t : ℝ} {a m₀ : Space}
    (hSlab : ∀ s ∈ Icc 0 T, (s, a) ∈ O) (hm₀ : m₀ ≠ 0)
    (ht : t ∈ Icc 0 T) (Y : Space) :
    ∃ V : Space, HasDerivAt (fun s => Ray.movingPlaneProjection
        (NormedSpace.normalize (transportedPhaseCovector X m₀ (s, a))) Y) V t ∧
      ‖V‖ ≤ 2*‖velocityJacobian v (flowLift X (t, a))‖*‖Y‖ := by
  have hRay := particleFlow_ray hO hU hX hv hmap hflow hinit hSlab hm₀
  exact Ray.ray_movingPlaneProjection_derivative_bound (hRay.2 t ht).2 (hRay.2 t ht).1 Y

end ChaplyginBlowup.Acoustic
