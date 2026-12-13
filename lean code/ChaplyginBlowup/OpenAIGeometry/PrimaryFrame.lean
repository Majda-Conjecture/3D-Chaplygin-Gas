import ChaplyginBlowup.OpenAIGeometry.Foundation
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.OrderClosed

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketCrossProduct.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! The ordinary Euclidean cross product as an actual bounded linear operator. -/

noncomputable section

namespace EulerPacketCrossProduct

open EulerSmoothLimit InnerProductSpace Matrix WithLp

def cross (a b : Space) : Space := toLp 2 (crossProduct (ofLp a) (ofLp b))

theorem cross_norm_le (a b : Space) : ‖cross a b‖ ≤ ‖a‖*‖b‖ := by
  rw [cross, InnerProductGeometry.norm_ofLp_crossProduct]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Real.sin_le_one _)

def crossLinear (a : Space) : Space →ₗ[ℝ] Space where
  toFun := cross a
  map_add' b c := by simp [cross, map_add]
  map_smul' c b := by simp [cross, map_smul]

def crossLeft (a : Space) : Space →L[ℝ] Space :=
  (crossLinear a).mkContinuous ‖a‖ (cross_norm_le a)

theorem crossLeft_apply (a b : Space) : crossLeft a b=cross a b := rfl

theorem crossLeft_norm_le (a : Space) : ‖crossLeft a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (cross_norm_le a)

theorem dot_eq_inner (a b : Space) : ofLp a ⬝ᵥ ofLp b=⟪a,b⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm _ _

theorem cross_cross (m a : Space) :
    cross m (cross m a)=⟪m,a⟫_ℝ • m-‖m‖^2 • a := by
  simp only [cross, ofLp_toLp, cross_cross_eq_smul_sub_smul', toLp_sub, toLp_smul,
    toLp_ofLp, dot_eq_inner, real_inner_self_eq_norm_sq]

theorem cross_negative_normalized (m a : Space) (hm : m ≠ 0)
    (ha : ⟪m,a⟫_ℝ=0) : cross m (-((‖m‖^2)⁻¹) • cross m a)=a := by
  change crossLeft m (-((‖m‖^2)⁻¹) • cross m a)=a
  rw [map_smul, crossLeft_apply, cross_cross, ha, zero_smul, zero_sub, smul_neg,
    smul_smul]
  have hnorm : ‖m‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  simp only [neg_mul, inv_mul_cancel₀ hnorm, neg_smul, one_smul, neg_neg]

/-- Its normalization is exactly the linear map used inside the angular primitive for Q. -/
def potentialMultiplier (m : Space) : Space →L[ℝ] Space :=
  (-((‖m‖^2)⁻¹)) • crossLeft m

theorem potentialMultiplier_apply (m a : Space) :
    potentialMultiplier m a=(-((‖m‖^2)⁻¹)) • cross m a := rfl

theorem cross_potentialMultiplier (m a : Space) (hm : m ≠ 0)
    (ha : ⟪m,a⟫_ℝ=0) : cross m (potentialMultiplier m a)=a :=
  cross_negative_normalized m a hm ha

end EulerPacketCrossProduct

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketNormalizedPrimary.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
Differentiating the actual normalized ray and primary velocity.  The rates
are derived from the physical ODEs; no normalized-frame equation is assumed.
-/

noncomputable section


namespace EulerPacketNormalizedPrimary

open InnerProductSpace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unit (x : E) : E := ‖x‖⁻¹ • x

theorem unit_norm {x : E} (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀]
  exact norm_ne_zero_iff.mpr hx

theorem unit_inner_self {x : E} (hx : x ≠ 0) : ⟪unit x, unit x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, unit_norm hx]
  norm_num

theorem unit_inner_zero {x y : E} (hxy : ⟪x,y⟫_ℝ = 0) : ⟪unit x, unit y⟫_ℝ = 0 := by
  simp only [unit, real_inner_smul_left, real_inner_smul_right, hxy, mul_zero]

theorem norm_hasDerivAt {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (hft : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) (⟪f t,f'⟫_ℝ / ‖f t‖) t := by
  have hn := norm_ne_zero_iff.mpr hft
  have hh := hf.norm_sq.sqrt (pow_ne_zero 2 hn)
  have he : (fun s => Real.sqrt (‖f s‖^2)) = (fun s => ‖f s‖) := by
    funext s
    exact Real.sqrt_sq (norm_nonneg _)
  rw [he, Real.sqrt_sq (norm_nonneg _)] at hh
  convert hh using 1
  field_simp

theorem unit_hasDerivAt {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (hft : f t ≠ 0) :
    HasDerivAt (fun s => unit (f s))
      (‖f t‖⁻¹ • f' - (⟪f t,f'⟫_ℝ / ‖f t‖^3) • f t) t := by
  have hn := norm_ne_zero_iff.mpr hft
  have h := ((norm_hasDerivAt hf hft).inv hn).smul hf
  have he : -(⟪f t,f'⟫_ℝ / ‖f t‖) / ‖f t‖^2 = -(⟪f t,f'⟫_ℝ / ‖f t‖^3) := by
    field_simp
  change HasDerivAt (fun s => unit (f s))
    (‖f t‖⁻¹ • f' + (-(⟪f t,f'⟫_ℝ / ‖f t‖) / ‖f t‖^2) • f t) t at h
  rw [he] at h
  simpa only [neg_smul, sub_eq_add_neg, add_comm] using h

theorem norm_hasDerivWithinAt {f : ℝ → E} {f' : E} {t : ℝ} {S : Set ℝ}
    (hf : HasDerivWithinAt f f' S t) (hft : f t ≠ 0) :
    HasDerivWithinAt (fun s => ‖f s‖) (⟪f t,f'⟫_ℝ / ‖f t‖) S t := by
  have hn := norm_ne_zero_iff.mpr hft
  have hh := hf.norm_sq.sqrt (pow_ne_zero 2 hn)
  have he : (fun s => Real.sqrt (‖f s‖^2)) = (fun s => ‖f s‖) := by
    funext s
    exact Real.sqrt_sq (norm_nonneg _)
  rw [he, Real.sqrt_sq (norm_nonneg _)] at hh
  convert hh using 1
  field_simp

theorem unit_hasDerivWithinAt {f : ℝ → E} {f' : E} {t : ℝ} {S : Set ℝ}
    (hf : HasDerivWithinAt f f' S t) (hft : f t ≠ 0) :
    HasDerivWithinAt (fun s => unit (f s))
      (‖f t‖⁻¹ • f' - (⟪f t,f'⟫_ℝ / ‖f t‖^3) • f t) S t := by
  have hn := norm_ne_zero_iff.mpr hft
  have h := ((norm_hasDerivWithinAt hf hft).inv hn).smul hf
  have he : -(⟪f t,f'⟫_ℝ / ‖f t‖) / ‖f t‖^2 = -(⟪f t,f'⟫_ℝ / ‖f t‖^3) := by
    field_simp
  change HasDerivWithinAt (fun s => unit (f s))
    (‖f t‖⁻¹ • f' + (-(⟪f t,f'⟫_ℝ / ‖f t‖) / ‖f t‖^2) • f t) S t at h
  rw [he] at h
  simpa only [neg_smul, sub_eq_add_neg, add_comm] using h

variable [CompleteSpace E]

def rayRate (B : E →L[ℝ] E) (p : E) : E := -B.adjoint p + ⟪p,B p⟫_ℝ • p

def velocityRate (B : E →L[ℝ] E) (p q : E) : E :=
  -B q + (2*⟪p,B q⟫_ℝ) • p + ⟪q,B q⟫_ℝ • q

theorem normalized_ray_hasDerivAt (B : E →L[ℝ] E) {m : ℝ → E} {t : ℝ}
    (hm : HasDerivAt m (-B.adjoint (m t)) t) (hm0 : m t ≠ 0) :
    HasDerivAt (fun s => unit (m s)) (rayRate B (unit (m t))) t := by
  have h := unit_hasDerivAt hm hm0
  convert h using 1
  unfold rayRate unit
  rw [inner_neg_right, adjoint_inner_right, real_inner_comm (m t) (B (m t))]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, smul_smul,
    div_eq_mul_inv, neg_mul, neg_smul, smul_neg]
  module

omit [CompleteSpace E] in
theorem normalized_velocity_hasDerivAt (B : E →L[ℝ] E) {m v : ℝ → E} {t : ℝ}
    (hv : HasDerivAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) t)
    (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) :
    HasDerivAt (fun s => unit (v s)) (velocityRate B (unit (m t)) (unit (v t))) t := by
  have h := unit_hasDerivAt hv hv0
  have hvm : ⟪v t,m t⟫_ℝ = 0 := (real_inner_comm _ _).trans hmv
  convert h using 1
  unfold velocityRate unit
  simp only [inner_add_right, inner_neg_right, real_inner_smul_right, hvm, mul_zero,
    add_zero, map_smul, real_inner_smul_left, smul_smul, smul_add, div_eq_mul_inv,
    neg_mul, neg_smul, smul_neg]
  module

theorem normalized_ray_hasDerivWithinAt (B : E →L[ℝ] E) {m : ℝ → E} {t : ℝ} {S : Set ℝ}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t) (hm0 : m t ≠ 0) :
    HasDerivWithinAt (fun s => unit (m s)) (rayRate B (unit (m t))) S t := by
  have h := unit_hasDerivWithinAt hm hm0
  convert h using 1
  unfold rayRate unit
  rw [inner_neg_right, adjoint_inner_right, real_inner_comm (m t) (B (m t))]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, smul_smul,
    div_eq_mul_inv, neg_mul, neg_smul, smul_neg]
  module

omit [CompleteSpace E] in
theorem normalized_velocity_hasDerivWithinAt (B : E →L[ℝ] E)
    {m v : ℝ → E} {t : ℝ} {S : Set ℝ}
    (hv : HasDerivWithinAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) S t)
    (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) :
    HasDerivWithinAt (fun s => unit (v s)) (velocityRate B (unit (m t)) (unit (v t))) S t := by
  have h := unit_hasDerivWithinAt hv hv0
  have hvm : ⟪v t,m t⟫_ℝ = 0 := (real_inner_comm _ _).trans hmv
  convert h using 1
  unfold velocityRate unit
  simp only [inner_add_right, inner_neg_right, real_inner_smul_right, hvm, mul_zero,
    add_zero, map_smul, real_inner_smul_left, smul_smul, smul_add, div_eq_mul_inv,
    neg_mul, neg_smul, smul_neg]
  module

end EulerPacketNormalizedPrimary

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketMovingFrame.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The oriented orthonormal frame built from the actual normalized primary.
Its angular-velocity entries are derived from the physical ODEs and agree
with the `frameSkew` matrix used in the source propagation estimates.
-/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketCrossProduct EulerPacketNormalizedPrimary
  InnerProductSpace ContinuousLinearMap Matrix WithLp

def crossBilinear : Space →L[ℝ] Space →L[ℝ] Space :=
  ({ toFun := crossLeft
     map_add' a b := by
       apply ContinuousLinearMap.ext
       intro x
       simp [crossLeft_apply, cross, map_add]
     map_smul' r a := by
       apply ContinuousLinearMap.ext
       intro x
       simp [crossLeft_apply, cross, map_smul] } : Space →ₗ[ℝ] (Space →L[ℝ] Space)).mkContinuous 1
    (fun a => by
      change ‖crossLeft a‖ ≤ 1*‖a‖
      simpa only [one_mul] using crossLeft_norm_le a)

theorem crossBilinear_apply (a b : Space) : crossBilinear a b = cross a b := rfl

theorem cross_hasDerivAt {p q : ℝ → Space} {p' q' : Space} {t : ℝ}
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s => cross (p s) (q s)) (cross p' (q t) + cross (p t) q') t := by
  have h := (crossBilinear.hasFDerivAt.comp_hasDerivAt t hp).clm_apply hq
  simpa only [Function.comp_def, crossBilinear_apply] using h

theorem cross_hasDerivWithinAt {p q : ℝ → Space} {p' q' : Space} {t : ℝ} {S : Set ℝ}
    (hp : HasDerivWithinAt p p' S t) (hq : HasDerivWithinAt q q' S t) :
    HasDerivWithinAt (fun s => cross (p s) (q s)) (cross p' (q t) + cross (p t) q') S t := by
  have h := (crossBilinear.hasFDerivAt.comp_hasDerivWithinAt t hp).clm_apply hq
  simpa only [Function.comp_def, crossBilinear_apply] using h

theorem inner_cross_first (p q : Space) : ⟪p,cross p q⟫_ℝ = 0 := by
  rw [← dot_eq_inner]
  exact dot_self_cross (ofLp p) (ofLp q)

theorem inner_cross_second (p q : Space) : ⟪q,cross p q⟫_ℝ = 0 := by
  rw [← dot_eq_inner]
  exact dot_cross_self (ofLp p) (ofLp q)

theorem inner_cross_cross (p q r s : Space) :
    ⟪cross p q,cross r s⟫_ℝ = ⟪p,r⟫_ℝ*⟪q,s⟫_ℝ - ⟪p,s⟫_ℝ*⟪q,r⟫_ℝ := by
  simp only [← dot_eq_inner, cross]
  exact cross_dot_cross (ofLp p) (ofLp q) (ofLp r) (ofLp s)

theorem inner_cross_exchange_first (p q r : Space) :
    ⟪p,cross q r⟫_ℝ = -⟪q,cross p r⟫_ℝ := by
  simp only [← dot_eq_inner, cross]
  rw [triple_product_permutation, ← cross_anticomm (ofLp p) (ofLp r), dotProduct_neg]

theorem inner_cross_exchange_last (p q r : Space) :
    ⟪p,cross q r⟫_ℝ = -⟪r,cross q p⟫_ℝ := by
  simp only [← dot_eq_inner, cross]
  rw [triple_product_permutation, triple_product_permutation (ofLp q) (ofLp r) (ofLp p),
    ← cross_anticomm (ofLp q) (ofLp p), dotProduct_neg]

def frame (p q : Space) : Fin 3 → Space := ![p, q, cross p q]

def frameRate (B : Space →L[ℝ] Space) (p q : Space) : Fin 3 → Space :=
  ![rayRate B p, velocityRate B p q,
    cross (rayRate B p) q + cross p (velocityRate B p q)]

def frameMatrix (B : Space →L[ℝ] Space) (p q : Space) (i j : Fin 3) : ℝ :=
  ⟪frame p q i, B (frame p q j)⟫_ℝ

theorem frame_orthonormal (p q : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    Orthonormal ℝ (frame p q) := by
  have hqp : ⟪q,p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpq
  have hnp : ⟪cross p q,p⟫_ℝ = 0 := (real_inner_comm _ _).trans (inner_cross_first p q)
  have hnq : ⟪cross p q,q⟫_ℝ = 0 := (real_inner_comm _ _).trans (inner_cross_second p q)
  have hnn : ⟪cross p q,cross p q⟫_ℝ = 1 := by
    rw [inner_cross_cross, hp, hq, hpq, hqp]
    norm_num
  apply orthonormal_iff_ite.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [frame]
  · exact hp
  · exact hpq
  · exact inner_cross_first p q
  · exact hqp
  · exact hq
  · exact inner_cross_second p q
  · exact hnp
  · exact hnq
  · exact hnn

def frameBasis (p q : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    OrthonormalBasis (Fin 3) ℝ Space :=
  OrthonormalBasis.mk (frame_orthonormal p q hp hq hpq)
    ((frame_orthonormal p q hp hq hpq).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp [Space])).ge

theorem frameBasis_apply (p q : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) (i : Fin 3) :
    frameBasis p q hp hq hpq i = frame p q i := by
  simp only [frameBasis, OrthonormalBasis.coe_mk]

/-- All nine entries of the actual frame rate, including their signs. -/
theorem frameRate_skew (B : Space →L[ℝ] Space) (p q : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    ∀ i j, ⟪frame p q i, frameRate B p q j⟫_ℝ =
      EulerPacketRay.frameSkew (frameMatrix B p q) i j := by
  let n := cross p q
  have hqp : ⟪q,p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpq
  have hpn : ⟪p,n⟫_ℝ = 0 := inner_cross_first p q
  have hqn : ⟪q,n⟫_ℝ = 0 := inner_cross_second p q
  have hnp : ⟪n,p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpn
  have hnq : ⟪n,q⟫_ℝ = 0 := (real_inner_comm _ _).trans hqn
  have hpp : ⟪p,rayRate B p⟫_ℝ = 0 := by
    simp only [rayRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      adjoint_inner_right, hp, mul_one]
    rw [real_inner_comm p (B p)]
    ring
  have hqp' : ⟪q,rayRate B p⟫_ℝ = -⟪p,B q⟫_ℝ := by
    simp only [rayRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      adjoint_inner_right, hqp, mul_zero, add_zero]
    rw [real_inner_comm p (B q)]
  have hnp' : ⟪n,rayRate B p⟫_ℝ = -⟪p,B n⟫_ℝ := by
    simp only [rayRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      adjoint_inner_right, hnp, mul_zero, add_zero]
    rw [real_inner_comm p (B n)]
  have hpq' : ⟪p,velocityRate B p q⟫_ℝ = ⟪p,B q⟫_ℝ := by
    simp only [velocityRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      hp, hpq, mul_one, mul_zero, add_zero]
    ring
  have hqq : ⟪q,velocityRate B p q⟫_ℝ = 0 := by
    simp only [velocityRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      hq, hqp, mul_one, mul_zero, add_zero]
    ring
  have hnq' : ⟪n,velocityRate B p q⟫_ℝ = -⟪n,B q⟫_ℝ := by
    simp only [velocityRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      hnp, hnq, mul_zero, add_zero]
  have hpn' : ⟪p,cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = ⟪p,B n⟫_ℝ := by
    rw [inner_add_right, inner_cross_first, add_zero, inner_cross_exchange_first]
    rw [real_inner_comm n (rayRate B p), hnp', neg_neg]
  have hqn' : ⟪q,cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = ⟪n,B q⟫_ℝ := by
    rw [inner_add_right, inner_cross_second, zero_add, inner_cross_exchange_last]
    rw [real_inner_comm n (velocityRate B p q), hnq', neg_neg]
  have hnn : ⟪n,cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = 0 := by
    change ⟪cross p q,cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = _
    rw [inner_add_right, inner_cross_cross, inner_cross_cross, hpp, hqq, hpq, hqp]
    ring
  intro i j
  fin_cases i <;> fin_cases j <;>
    dsimp [frame, frameRate, frameMatrix, EulerPacketRay.frameSkew]
  · exact hpp
  · exact hpq'
  · exact hpn'
  · exact hqp'
  · exact hqq
  · exact hqn'
  · exact hnp'
  · exact hnq'
  · exact hnn

def normalizedFrame (m v : ℝ → Space) (t : ℝ) : Fin 3 → Space := frame (unit (m t)) (unit (v t))

theorem normalizedFrame_hasDerivAt (B : Space →L[ℝ] Space) {m v : ℝ → Space} {t : ℝ}
    (hm : HasDerivAt m (-B.adjoint (m t)) t)
    (hv : HasDerivAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) (i : Fin 3) :
    HasDerivAt (fun s => normalizedFrame m v s i)
      (frameRate B (unit (m t)) (unit (v t)) i) t := by
  have hp := normalized_ray_hasDerivAt B hm hm0
  have hq := normalized_velocity_hasDerivAt B hv hv0 hmv
  fin_cases i
  · exact hp
  · exact hq
  · exact cross_hasDerivAt hp hq

theorem normalizedFrame_hasDerivWithinAt (B : Space →L[ℝ] Space)
    {m v : ℝ → Space} {t : ℝ} {S : Set ℝ}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t)
    (hv : HasDerivWithinAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) S t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) (i : Fin 3) :
    HasDerivWithinAt (fun s => normalizedFrame m v s i)
      (frameRate B (unit (m t)) (unit (v t)) i) S t := by
  have hp := normalized_ray_hasDerivWithinAt B hm hm0
  have hq := normalized_velocity_hasDerivWithinAt B hv hv0 hmv
  fin_cases i
  · exact hp
  · exact hq
  · exact cross_hasDerivWithinAt hp hq

/-- The source skew matrix is now identified with the derivative of the
actual normalized ray/velocity frame. -/
theorem normalizedFrame_skew (B : Space →L[ℝ] Space) {m v : ℝ → Space} {t : ℝ}
    (hm : HasDerivAt m (-B.adjoint (m t)) t)
    (hv : HasDerivAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) (i j : Fin 3) :
    ⟪normalizedFrame m v t i, deriv (fun s => normalizedFrame m v s j) t⟫_ℝ =
      EulerPacketRay.frameSkew (frameMatrix B (unit (m t)) (unit (v t))) i j := by
  rw [(normalizedFrame_hasDerivAt B hm hv hm0 hv0 hmv j).deriv]
  exact frameRate_skew B (unit (m t)) (unit (v t))
    (unit_inner_self hm0) (unit_inner_self hv0) (unit_inner_zero hmv) i j

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketFrameCoefficients.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The physical parent decomposition and moving-frame coefficient bounds in
source (23).  Frame motion and primary shear motion are derived from the
actual homogeneous ray and velocity equations.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketCrossProduct
  EulerPacketRay InnerProductSpace ContinuousLinearMap

theorem abs_inner_map_le (B : Space →L[ℝ] Space) {p q : Space}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : |⟪p,B q⟫_ℝ| ≤ ‖B‖ := by
  have h := (abs_real_inner_le_norm p (B q)).trans
    (mul_le_mul_of_nonneg_left (B.le_opNorm q) (norm_nonneg p))
  simpa only [hp, hq, mul_one, one_mul] using h

theorem frameMatrix_abs_le (B : Space →L[ℝ] Space) (p q : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0)
    (i j : Fin 3) : |frameMatrix B p q i j| ≤ ‖B‖ :=
  abs_inner_map_le B ((frame_orthonormal p q hp hq hpq).norm_eq_one i)
    ((frame_orthonormal p q hp hq hpq).norm_eq_one j)

/-- The shear is exactly the `(q,p)` entry in the actual orthonormal frame. -/
theorem frameMatrix_parent (B E : Space →L[ℝ] Space) (h : ℝ) (p q : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    frameMatrix (B + h • rankOne ℝ q p + E) p q =
      parentEntry (frameMatrix B p q) (frameMatrix E p q) h := by
  have horth := orthonormal_iff_ite.mp (frame_orthonormal p q hp hq hpq)
  have hi (i : Fin 3) : ⟪frame p q i,q⟫_ℝ = if i = 1 then 1 else 0 := by
    simpa only [frame, Matrix.cons_val_one, Matrix.cons_val_zero] using horth i 1
  have hj (j : Fin 3) : ⟪p,frame p q j⟫_ℝ = if 0 = j then 1 else 0 := by
    simpa only [frame, Matrix.cons_val_zero] using horth 0 j
  funext i j
  simp only [frameMatrix, add_apply, smul_apply, rankOne_apply, inner_add_right,
    real_inner_smul_right, hi, hj, parentEntry]
  fin_cases i <;> fin_cases j <;> norm_num
  ring

theorem rayRate_norm_le (B : Space →L[ℝ] Space) {p : Space} (hp : ‖p‖ = 1) :
    ‖rayRate B p‖ ≤ 2*‖B‖ := by
  have hB : ‖B.adjoint p‖ ≤ ‖B‖ := by
    simpa only [hp, mul_one, LinearIsometryEquiv.norm_map] using B.adjoint.le_opNorm p
  have hi := abs_inner_map_le B hp hp
  have h := norm_add_le (-B.adjoint p) (⟪p,B p⟫_ℝ • p)
  simp only [norm_neg, norm_smul, Real.norm_eq_abs, hp, mul_one] at h
  exact h.trans (by linarith only [hB, hi])

theorem velocityRate_norm_le (B : Space →L[ℝ] Space) {p q : Space}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : ‖velocityRate B p q‖ ≤ 4*‖B‖ := by
  have hB : ‖B q‖ ≤ ‖B‖ := by simpa only [hq, mul_one] using B.le_opNorm q
  have hi := abs_inner_map_le B hp hq
  have hj := abs_inner_map_le B hq hq
  have h1 := norm_add_le (-B q) ((2*⟪p,B q⟫_ℝ) • p)
  have h2 := norm_add_le (-B q+(2*⟪p,B q⟫_ℝ) • p) (⟪q,B q⟫_ℝ • q)
  simp only [norm_neg, norm_smul, Real.norm_eq_abs, hp, hq, mul_one, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at h1 h2
  change ‖-B q+(2*⟪p,B q⟫_ℝ) • p+⟪q,B q⟫_ℝ • q‖ ≤ 4*‖B‖
  linarith only [h1, h2, hB, hi, hj]

theorem frameRate_norm_le (B : Space →L[ℝ] Space) (p q : Space)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (i : Fin 3) :
    ‖frameRate B p q i‖ ≤ 6*‖B‖ := by
  have hr := rayRate_norm_le B hp
  have hv := velocityRate_norm_le B hp hq
  fin_cases i
  · change ‖rayRate B p‖ ≤ 6*‖B‖
    linarith only [hr, norm_nonneg B]
  · change ‖velocityRate B p q‖ ≤ 6*‖B‖
    linarith only [hv, norm_nonneg B]
  · change ‖cross (rayRate B p) q+cross p (velocityRate B p q)‖ ≤ 6*‖B‖
    have h := (norm_add_le _ _).trans (add_le_add
      (cross_norm_le (rayRate B p) q) (cross_norm_le p (velocityRate B p q)))
    simp only [hp, hq, mul_one, one_mul] at h
    linarith only [h, hr, hv]

def frameMatrixRate (B B₁ : Space →L[ℝ] Space) (p q : Space) (i j : Fin 3) : ℝ :=
  ⟪frameRate B p q i,B (frame p q j)⟫_ℝ +
    ⟪frame p q i,B₁ (frame p q j)+B (frameRate B p q j)⟫_ℝ

theorem frameMatrix_hasDerivWithinAt {B : ℝ → Space →L[ℝ] Space}
    {B₁ : Space →L[ℝ] Space} {m v : ℝ → Space} {t : ℝ} {S : Set ℝ}
    (hB : HasDerivWithinAt B B₁ S t)
    (hm : HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hv : HasDerivWithinAt v (-(B t) (v t) +
      (2*⟪m t,(B t) (v t)⟫_ℝ / ‖m t‖^2) • m t) S t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) (i j : Fin 3) :
    HasDerivWithinAt (fun s => frameMatrix (B s) (unit (m s)) (unit (v s)) i j)
      (frameMatrixRate (B t) B₁ (unit (m t)) (unit (v t)) i j) S t := by
  have hi := normalizedFrame_hasDerivWithinAt (B t) hm hv hm0 hv0 hmv i
  have hj := normalizedFrame_hasDerivWithinAt (B t) hm hv hm0 hv0 hmv j
  exact (hi.inner ℝ (hB.clm_apply hj)).congr_deriv (add_comm _ _)

theorem frameMatrixRate_abs_le (B B₁ : Space →L[ℝ] Space) (p q : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0)
    (i j : Fin 3) : |frameMatrixRate B B₁ p q i j| ≤ ‖B₁‖+12*‖B‖^2 := by
  have hn := (frame_orthonormal p q hp hq hpq).norm_eq_one
  have hp' : ‖p‖ = 1 := by simpa only [frame, Matrix.cons_val_zero] using hn 0
  have hq' : ‖q‖ = 1 := by
    simpa only [frame, Matrix.cons_val_one, Matrix.cons_val_zero] using hn 1
  have hr := frameRate_norm_le B p q hp' hq' i
  have hs := frameRate_norm_le B p q hp' hq' j
  have hBj : ‖B (frame p q j)‖ ≤ ‖B‖ := by simpa only [hn, mul_one] using B.le_opNorm (frame p q j)
  have hB₁j : ‖B₁ (frame p q j)‖ ≤ ‖B₁‖ := by simpa only [hn, mul_one] using B₁.le_opNorm (frame p q j)
  have hBr := B.le_opNorm (frameRate B p q j)
  have h1 := (abs_real_inner_le_norm (frameRate B p q i) (B (frame p q j))).trans
    (mul_le_mul hr hBj (norm_nonneg _) (by positivity : 0 ≤ 6*‖B‖))
  have h2 := abs_real_inner_le_norm (frame p q i) (B₁ (frame p q j)+B (frameRate B p q j))
  rw [hn i, one_mul] at h2
  have h3 := norm_add_le (B₁ (frame p q j)) (B (frameRate B p q j))
  have h4 := mul_le_mul_of_nonneg_left hs (norm_nonneg B)
  have h5 := abs_add_le ⟪frameRate B p q i,B (frame p q j)⟫_ℝ
    ⟪frame p q i,B₁ (frame p q j)+B (frameRate B p q j)⟫_ℝ
  unfold frameMatrixRate
  nlinarith only [h1, h2, h3, h4, h5, hB₁j, hBr]

def primaryShear (c : ℝ) (m v : ℝ → Space) (t : ℝ) : ℝ := c*(‖m t‖*‖v t‖)

/-- In particular, the logarithmic shear law in source (23) holds for the
actual amplitude `c * ‖m‖ * ‖v‖`. -/
theorem primaryShear_hasDerivWithinAt (B : Space →L[ℝ] Space) (c : ℝ)
    {m v : ℝ → Space} {t : ℝ} {S : Set ℝ}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t)
    (hv : HasDerivWithinAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) S t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) :
    HasDerivWithinAt (primaryShear c m v)
      (-(frameMatrix B (unit (m t)) (unit (v t)) 0 0+
        frameMatrix B (unit (m t)) (unit (v t)) 1 1)*primaryShear c m v t) S t := by
  have hmnorm := norm_ne_zero_iff.mpr hm0
  have hvnorm := norm_ne_zero_iff.mpr hv0
  have hmn : HasDerivWithinAt (fun s => ‖m s‖)
      (-⟪unit (m t),B (unit (m t))⟫_ℝ*‖m t‖) S t := by
    apply (norm_hasDerivWithinAt hm hm0).congr_deriv
    simp only [unit, inner_neg_right, adjoint_inner_right,
      real_inner_comm (B (m t)) (m t), map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hvn : HasDerivWithinAt (fun s => ‖v s‖)
      (-⟪unit (v t),B (unit (v t))⟫_ℝ*‖v t‖) S t := by
    have hvm : ⟪v t,m t⟫_ℝ = 0 := (real_inner_comm _ _).trans hmv
    apply (norm_hasDerivWithinAt hv hv0).congr_deriv
    simp only [unit, inner_add_right, inner_neg_right, real_inner_smul_right, hvm,
      mul_zero, add_zero, map_smul, real_inner_smul_left]
    field_simp
  convert! (hmn.mul hvn).const_mul c using 1
  dsimp [primaryShear, frameMatrix, frame]
  ring

theorem primaryShear_rate_bound (B : Space →L[ℝ] Space) (c : ℝ)
    (m v : ℝ → Space) (t : ℝ) (hm0 : m t ≠ 0) (hv0 : v t ≠ 0)
    (hmv : ⟪m t,v t⟫_ℝ = 0) :
    |-(frameMatrix B (unit (m t)) (unit (v t)) 0 0+
      frameMatrix B (unit (m t)) (unit (v t)) 1 1)*primaryShear c m v t| ≤
        2*‖B‖*|primaryShear c m v t| := by
  have hp := unit_inner_self hm0
  have hq := unit_inner_self hv0
  have hpq := unit_inner_zero hmv
  have h0 := frameMatrix_abs_le B _ _ hp hq hpq 0 0
  have h1 := frameMatrix_abs_le B _ _ hp hq hpq 1 1
  rw [abs_mul, abs_neg]
  have hsum : |frameMatrix B (unit (m t)) (unit (v t)) 0 0+
      frameMatrix B (unit (m t)) (unit (v t)) 1 1| ≤ 2*‖B‖ := by
    linarith only [abs_add_le (frameMatrix B (unit (m t)) (unit (v t)) 0 0)
      (frameMatrix B (unit (m t)) (unit (v t)) 1 1), h0, h1]
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/ClosedIntervalDerivativeExtension.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
An explicit extension converts one-sided derivatives on a nondegenerate
closed time interval into ordinary derivatives there.  It uses affine tails
whose slopes are the actual endpoint derivatives.
-/

noncomputable section


namespace EulerClosedIntervalDerivativeExtension

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineExtension (f : ℝ → E) (g₀ gT : E) (T t : ℝ) : E :=
  if t < 0 then f 0 + t • g₀ else if T < t then f T + (t-T) • gT else f t

theorem affineExtension_eq {f : ℝ → E} {g₀ gT : E} {T t : ℝ}
    (ht : t ∈ Icc 0 T) : affineExtension f g₀ gT T t = f t := by
  simp only [affineExtension, not_lt.mpr ht.1, not_lt.mpr ht.2, ite_false]

theorem affineExtension_eq_left {f : ℝ → E} {g₀ gT : E} {T t : ℝ}
    (hT : 0 ≤ T) (ht : t ≤ 0) : affineExtension f g₀ gT T t = f 0+t • g₀ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [affineExtension, not_lt.mpr hT]
  · simp only [affineExtension, ht, ite_true]

theorem affineExtension_eq_right {f : ℝ → E} {g₀ gT : E} {T t : ℝ}
    (hT : 0 ≤ T) (ht : T ≤ t) : affineExtension f g₀ gT T t = f T+(t-T) • gT := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [affineExtension, not_lt.mpr hT]
  · simp only [affineExtension, not_lt.mpr (hT.trans ht.le), ht, ite_false, ite_true]

/-- No continuity of the derivative is needed: the matching endpoint slopes
and the one-sided derivative suffice. -/
theorem affineExtension_hasDerivAt {f g : ℝ → E} {T t : ℝ}
    (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hf : HasDerivWithinAt f (g t) (Icc 0 T) t) :
    HasDerivAt (affineExtension f (g 0) (g T) T) (g t) t := by
  have hwithin : HasDerivWithinAt (affineExtension f (g 0) (g T) T) (g t) (Icc 0 T) t :=
    hf.congr_of_mem (fun _ hs => affineExtension_eq hs) ht
  by_cases ht0 : t = 0
  · subst t
    have hleft : HasDerivAt (fun s : ℝ => f 0+s • g 0) (g 0) 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const (g 0)).const_add (f 0)
    have hl := hleft.hasDerivWithinAt.congr_of_mem
      (fun s (hs : s ∈ Iic (0:ℝ)) => affineExtension_eq_left (gT := g T) hT.le hs) self_mem_Iic
    have hr := hwithin.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · by_cases htT : t = T
    · subst t
      have hright : HasDerivAt (fun s : ℝ => f T+(s-T) • g T) (g T) T := by
        simpa only [one_smul, id_eq] using (((hasDerivAt_id T).sub_const T).smul_const (g T)).const_add (f T)
      have hr := hright.hasDerivWithinAt.congr_of_mem
        (fun s (hs : s ∈ Ici T) => affineExtension_eq_right (g₀ := g 0) hT.le hs) self_mem_Ici
      have hl := hwithin.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hT)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
    · exact hwithin.hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ht0))
        (lt_of_le_of_ne ht.2 htT))

theorem exists_extension {f g : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (g t) (Icc 0 T) t) :
    ∃ F : ℝ → E, EqOn F f (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt F (g t) t := by
  refine ⟨affineExtension f (g 0) (g T) T, fun _ ht => affineExtension_eq ht, ?_⟩
  intro t ht
  exact affineExtension_hasDerivAt hT ht (hf t ht)

end EulerClosedIntervalDerivativeExtension

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketCoefficientMotion.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Normalized coefficient motion from genuine one-sided time derivatives. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketCoefficientControl EulerClosedIntervalDerivativeExtension

/-- The existing quantitative motion estimate applies on closed intervals
without assuming an extension of the original coefficient paths. -/
theorem normalized_motion_errors_within
    {a ε Θ G d β : ℝ} {B E : ℝ → Fin 3 → Fin 3 → ℝ}
    {h h₁ b₁ k₁ : ℝ → ℝ}
    (ha : 1 / 2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hsmall : 16 * (ε * Θ * G ^ 2 + d) ≤ 1)
    (hB : ∀ t ∈ Icc 0 Θ, ∀ i j, |B t i j| ≤ G)
    (hE : ∀ t ∈ Icc 0 Θ, ∀ i j, |E t i j| ≤ d)
    (hb : ∀ t ∈ Icc 0 Θ, HasDerivWithinAt (fun s => B s 0 1) (b₁ t) (Icc 0 Θ) t)
    (hk : ∀ t ∈ Icc 0 Θ, HasDerivWithinAt (fun s => B s 2 1) (k₁ t) (Icc 0 Θ) t)
    (hbBound : ∀ t ∈ Icc 0 Θ, |b₁ t| ≤ 2 * ε * G ^ 2)
    (hkBound : ∀ t ∈ Icc 0 Θ, |k₁ t| ≤ 2 * ε * G ^ 2)
    (hShear : ∀ t ∈ Icc 0 Θ, HasDerivWithinAt h (h₁ t) (Icc 0 Θ) t)
    (hShearBound : ∀ t ∈ Icc 0 Θ, |h₁ t| ≤ (4 * ε * G) * |h t|)
    (hb0 : B 0 0 1 = a) (hk0 : B 0 2 1 = a * β) (hh0 : h 0 = a / ε ^ 2) :
    let e := 16 * (ε * Θ * G ^ 2 + d)
    ε ≤ e ∧ ∀ t ∈ Icc 0 Θ,
      (∀ i j, |ε * B t i j / a| ≤ e) ∧
      (∀ i j, |E t i j / a| ≤ e) ∧
      |ε ^ 2 * h t / a - 1| ≤ e ∧
      |B t 0 1 / a - 1| ≤ e ∧ |B t 2 1 / a - β| ≤ e := by
  have hΘ0 : 0 < Θ := by linarith
  have h0 : (0:ℝ) ∈ Icc 0 Θ := ⟨le_rfl, hΘ0.le⟩
  obtain ⟨b', hbeq, hbd⟩ := exists_extension hΘ0 hb
  obtain ⟨k', hkeq, hkd⟩ := exists_extension hΘ0 hk
  obtain ⟨h', hheq, hhd⟩ := exists_extension hΘ0 hShear
  let B' : ℝ → Fin 3 → Fin 3 → ℝ := fun t i j =>
    if i = 0 ∧ j = 1 then b' t else if i = 2 ∧ j = 1 then k' t else B t i j
  have hBeq : ∀ t ∈ Icc 0 Θ, ∀ i j, B' t i j = B t i j := by
    intro t ht i j
    dsimp [B']
    split_ifs with hb hk
    · rcases hb with ⟨rfl, rfl⟩
      exact hbeq ht
    · rcases hk with ⟨rfl, rfl⟩
      exact hkeq ht
    · rfl
  have hB' : ∀ t ∈ Icc 0 Θ, ∀ i j, |B' t i j| ≤ G := by
    intro t ht i j
    rw [hBeq t ht]
    exact hB t ht i j
  have hb' : ∀ t ∈ Icc 0 Θ, HasDerivAt (fun s => B' s 0 1) (b₁ t) t := by
    intro t ht
    simpa [B'] using hbd t ht
  have hk' : ∀ t ∈ Icc 0 Θ, HasDerivAt (fun s => B' s 2 1) (k₁ t) t := by
    intro t ht
    simpa [B'] using hkd t ht
  have hh' : ∀ t ∈ Icc 0 Θ, |h₁ t| ≤ (4*ε*G)*|h' t| := by
    intro t ht
    rw [hheq ht]
    exact hShearBound t ht
  have hb0' : B' 0 0 1 = a := (hBeq 0 h0 0 1).trans hb0
  have hk0' : B' 0 2 1 = a*β := (hBeq 0 h0 2 1).trans hk0
  have hh0' : h' 0 = a/ε^2 := (hheq h0).trans hh0
  have herr := normalized_motion_errors ha hε hΘ hG hd hsmall hB' hE hb' hk'
    hbBound hkBound hhd hh' hb0' hk0' hh0'
  refine ⟨herr.1, ?_⟩
  intro t ht
  simpa only [hBeq t ht, hheq ht] using herr.2 t ht

end EulerPacketMovingFrame

end
