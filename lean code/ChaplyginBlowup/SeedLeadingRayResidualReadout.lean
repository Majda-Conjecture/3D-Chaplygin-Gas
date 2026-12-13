import ChaplyginBlowup.SoundProfileTriangular
import ChaplyginBlowup.ProjectedSoundProfiles
import ChaplyginBlowup.Ray

/-! Read the ray equation from the first two vanishing coefficients of the
same expansion. The sound component of the second profile determines the
longitudinal part without differentiating any mean in time. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

theorem profileAngleDerivative_at_slice {U : SoundProfile} {z : SpaceTime} {θ : ℝ}
    (du : DifferentiableAt ℝ U (z,θ)) :
    HasDerivAt (fun q => U (z,q)) (profileAngleDerivative U (z,θ)) θ := by
  have d := du.hasFDerivAt.comp θ (hasFDerivAt_prodMk_right (𝕜 := ℝ) z θ)
  simpa only [Function.comp_def,profileAngleDerivative,comp_apply,inr_apply] using d.hasDerivAt

theorem leading_profile_perpendicular_of_zero_coefficient {N : ℕ} (hN : 1 ≤ N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    {z : SpaceTime} {θ d : ℝ} {a : Space} (dφ : DifferentiableAt ℝ φ z)
    (phase : materialDerivative (fun y => (Z y).fst) φ z = 0) (hc : (Z z).snd ≠ 0)
    (hd : d ≠ 0) (angle : profileAngleDerivative (V 1) (z,θ) = (d • a,0))
    (zero : soundProfileCoefficient N 0 Z φ V (z,θ) = 0) :
    ⟪spatialGradient φ z,a⟫_ℝ = 0 := by
  rw [soundProfileCoefficient,profileResidualCoefficient_initial hN] at zero
  have fast := soundFastSymbol_of_material_phase dφ phase (Z z).snd (profileAngleDerivative (V 1) (z,θ))
  have sym : (-(Z z).snd) • soundExchange (spatialGradient φ z) (profileAngleDerivative (V 1) (z,θ)) = 0 :=
    fast.symm.trans zero
  rw [angle] at sym
  have q := congrArg Prod.snd sym
  change (-(Z z).snd) * ⟪spatialGradient φ z,d • a⟫_ℝ = 0 at q
  rw [real_inner_smul_right] at q
  exact (mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (neg_ne_zero.mpr hc))).resolve_left hd

private theorem leading_linearized_velocity {Z : SpaceTime → SoundState} {a : SpaceTime → Space}
    {V : SoundProfile} {f : ℝ → ℝ} {z : SpaceTime} {θ : ℝ}
    (dZ : DifferentiableAt ℝ Z z) (da : DifferentiableAt ℝ a z) (dV : DifferentiableAt ℝ V (z,θ))
    (one : V = fun e => (f e.2 • a e.1,0)) :
    let v (y : SpaceTime) := (Z y).fst
    (profileLinearized Z V (z,θ)).fst =
      f θ • (materialDerivative v a z+velocityJacobian v z (a z)) := by
  intro v
  let c (y : SpaceTime) := (Z y).snd
  have eq : profileLinearized Z V (z,θ) =
      soundLinearization v c (fun y => (V (y,θ)).fst) (fun y => (V (y,θ)).snd) z :=
    profileLinearized_eq_slice dZ.fst dZ.snd dV
  rw [eq,one]
  change materialDerivative v (fun y => f θ • a y) z+velocityJacobian v z (f θ • a z)-
    spatialGradient (fun y => c y*0) z = _
  have zero : spatialGradient (fun y => c y*0) z = 0 := by
    rw [show (fun y => c y*0) = (fun _ : SpaceTime => (0:ℝ)) from funext fun _ => mul_zero _]
    apply ext_inner_right ℝ
    intro e
    rw [spatialGradient_inner (differentiableAt_const _),inner_zero_left]
    simp
  have mat : materialDerivative v (fun y => f θ • a y) z = f θ • materialDerivative v a z := by
    exact congrArg (fun D : SpaceTime →L[ℝ] Space => D (1,v z))
      (da.hasFDerivAt.const_smul (f θ)).fderiv
  rw [zero,sub_zero,mat,map_smul,smul_add]

theorem leading_ray_of_first_order_coefficient {N : ℕ} (hN : 1 < N)
    {Z : SpaceTime → SoundState} {f : ℝ → ℝ} {ψ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    {a : SpaceTime → Space} {z : SpaceTime} {θ : ℝ}
    (dZ : DifferentiableAt ℝ Z z) (dψ : DifferentiableAt ℝ ψ z) (da : DifferentiableAt ℝ a z)
    (d1 : DifferentiableAt ℝ (V 1) (z,θ))
    (phase : materialDerivative (fun y => (Z y).fst) ψ z = 0)
    (hc : (Z z).snd ≠ 0) (hf : f θ ≠ 0)
    (perp : ⟪spatialGradient ψ z,a z⟫_ℝ = 0) (one : V 1 = fun e => (f e.2 • a e.1,0))
    (angle : (profileAngleDerivative (V 2) (z,θ)).snd =
      (2*⟪spatialGradient ψ z,velocityJacobian (fun y => (Z y).fst) z (a z)⟫_ℝ/
        ((Z z).snd*‖spatialGradient ψ z‖^2))*f θ)
    (zero : soundProfileCoefficient N 1 Z ψ V (z,θ) = 0) :
    materialDerivative (fun y => (Z y).fst) a z =
      amplitudeRhs (velocityJacobian (fun y => (Z y).fst) z) (spatialGradient ψ z) (a z) := by
  let v (y : SpaceTime) := (Z y).fst
  let c := (Z z).snd
  let m := spatialGradient ψ z
  let J := velocityJacobian v z
  let h := 2*⟪m,J (a z)⟫_ℝ/‖m‖^2
  let d := 2*⟪m,J (a z)⟫_ℝ/(c*‖m‖^2)
  have oneVal : V 1 (z,θ) = (f θ • a z,0) := congrFun one (z,θ)
  have eq := soundProfileCoefficient_first_order (V := V) (w := (z,θ)) hN dψ phase perp oneVal
  have e := congrArg Prod.fst (eq.symm.trans zero)
  change (-c) • ((profileAngleDerivative (V 2) (z,θ)).snd • m)+(profileLinearized Z (V 1) (z,θ)).fst = 0 at e
  have angle' : (profileAngleDerivative (V 2) (z,θ)).snd = d*f θ := angle
  rw [angle',leading_linearized_velocity dZ da d1 one,neg_smul] at e
  have cd : c*d = h := by
    dsimp only [d,h]
    field_simp [show c ≠ 0 from hc]
  have balance : f θ • (materialDerivative v a z+J (a z)) = c • ((d*f θ) • m) := by
    calc
      _ = c • ((d*f θ) • m) + (-(c • ((d*f θ) • m))+f θ • (materialDerivative v a z+J (a z))) := by abel
      _ = _ := by rw [e,add_zero]
  have factors : c • ((d*f θ) • m) = f θ • (h • m) := by
    rw [smul_smul,smul_smul,← mul_assoc,cd,mul_comm]
  have same := smul_right_injective Space hf (balance.trans factors)
  change materialDerivative v a z = -(J (a z)) + h • m
  rw [← same]
  abel

end ChaplyginBlowup.Seed
