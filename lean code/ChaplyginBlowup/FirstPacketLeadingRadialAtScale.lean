import ChaplyginBlowup.FirstPacketLeadingRadialBudget
import ChaplyginBlowup.OuterSeedFirstRaySchedule

/-! Polynomial costs of the actual first parent are paid before its
new frequency. The original localization leaves a small radial reserve. -/

noncomputable section
open Set Filter EulerPacketMovingFrame
open scoped ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray

private theorem eventually_first_power_le_exp (C : ℝ) (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℝ in atTop, C*X^d ≤ Real.exp (b*X^(1/4:ℝ)) := by
  have limit : Tendsto (fun X : ℝ => C*(X^d*Real.exp (-b*X^(1/4:ℝ)))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,mul_zero] using
      (stretched_exponential_dominates_power (by norm_num : (0:ℝ) < 1/4) hb (d:ℝ)).const_mul C
  filter_upwards [limit.eventually_lt_const zero_lt_one] with X hX
  calc
    _ = (C*(X^d*Real.exp (-b*X^(1/4:ℝ))))*Real.exp (b*X^(1/4:ℝ)) := by
      rw [neg_mul,Real.exp_neg]
      field_simp
    _ ≤ 1*Real.exp (b*X^(1/4:ℝ)) := mul_le_mul_of_nonneg_right hX.le (Real.exp_nonneg _)
    _ = _ := one_mul _

/-- Retain the polynomial first-parent cost before using localization.
The factor two is the one in the actual Newton radial coefficient. -/
theorem FirstOuterRayPhysicalFlow.leading_radial_coefficient_le_polynomial
    {μ S ℓ K X B Vcap : ℝ} {v : SpaceTime → Space} {d : ℕ}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hμ : 0 ≤ μ) (hX : 1 ≤ X)
    (hB : 1 ≤ B) (hK : 1 ≤ K) (hKcap : K ≤ B*X^d)
    (hV₀ : 0 ≤ Vcap) (hVcap : Vcap ≤ B*X^d)
    (hTheta : ray.data.Θ ≤ 4*X^2) (hS : (X^(498:ℕ))⁻¹ ≤ S)
    (hChild : ray.data.hchild = Real.exp (X^(1/4:ℝ))) :
    let D := ray.data
    let C := 64*Real.exp 6*(4480*(4:ℝ)^10)*B^3
    2*μ*(8*Real.exp 6*D.hchild/D.s₀)*(560*D.Θ^10/D.ε)*(K*(1+Vcap)) ≤
      μ*Real.exp (X^(1/4:ℝ))*(C*X^(520+3*d)) := by
  intro D C
  have amplitude : 8*Real.exp 6*D.hchild/D.s₀ ≤ 16*Real.exp 6*Real.exp (X^(1/4:ℝ)) := by
    rw [hChild]
    apply (div_le_iff₀ D.ray_scale_pos).mpr
    calc
      _ = (16*Real.exp 6*Real.exp (X^(1/4:ℝ)))*((1:ℝ)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ray.initial_scale_lower (by positivity)
  have gram : K*(560*D.Θ^10/D.ε) ≤ (4480*(4:ℝ)^10)*(B*X^d)^2*X^520 := by
    calc
      _ ≤ K^2*(560*D.Θ^10/D.ε) := mul_le_mul_of_nonneg_right
        (by nlinarith only [hK]) (by positivity [D.epsilon_pos])
      _ ≤ (4480*(4:ℝ)^10)*K^2*X^520 :=
        ChaplyginBlowup.Ray.PhysicalGeometryData.gram_factor_le_of_first_seed_scale D
          (zero_lt_one.trans_le hX) hTheta hS ray.start ray.horizon
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hK) hKcap 2) (by positivity)) (by positivity)
  have velocity : 1+Vcap ≤ 2*(B*X^d) := by
    linarith only [hVcap,one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hX (n := d))]
  calc
    _ = (2*μ)*((8*Real.exp 6*D.hchild/D.s₀)*(K*(560*D.Θ^10/D.ε))*(1+Vcap)) := by ring
    _ ≤ (2*μ)*((16*Real.exp 6*Real.exp (X^(1/4:ℝ)))*
        ((4480*(4:ℝ)^10)*(B*X^d)^2*X^520)*(2*(B*X^d))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul amplitude gram (by positivity [D.epsilon_pos]) (by positivity)) velocity
        (by linarith only [hV₀]) (by positivity)) (by positivity)
    _ = _ := by dsimp only [C]; rw [pow_add,Nat.mul_comm 3 d,pow_mul X d 3]; ring

/-- The actual first leading wave pays its geometric eighth of the
radial reserve on the original physical window, uniformly in Mach number. -/
theorem eventually_first_packet_leading_radial_reserve
    {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) (d : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      let z := X^(1/4:ℝ)
      let ℓ := Real.exp (-8*z)
      ∀ {μ S K Vcap : ℝ} {v : SpaceTime → Space},
      ∀ ray : FirstOuterRayPhysicalFlow μ S ℓ K v,
      0 < μ → μ ≤ 1 → S ≤ 1 → 1 ≤ K → K ≤ B*X^d →
      0 ≤ Vcap → Vcap ≤ B*X^d → ray.data.Θ ≤ 4*X^2 → (X^(498:ℕ))⁻¹ ≤ S →
      ray.data.hchild = Real.exp z →
      let D := ray.data
      let Alead := 2*μ*(8*Real.exp 6*D.hchild/D.s₀)*(560*D.Θ^10/D.ε)*(K*(1+Vcap))
      let r := (ℓ/2)*K
      let Ω := Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
      let φ (q : SpaceTime) := innerSL ℝ
        (EulerPacketCrossProduct.cross (axis 0) (axis 1)) ((ray.maps q.1).symm q.2)
      0 ≤ Alead ∧ 2*r ≤ Real.exp (-7*z) ∧
      ENNReal.ofReal Alead*(ENNReal.ofReal (2*r)+
        (ENNReal.ofReal (S/μ))^(3/4:ℝ)*(ENNReal.ofReal (2*r))^(1/4:ℝ)) ≤ ENNReal.ofReal (ε/8) ∧
      ∀ {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
      FirstOuterPacketLeadingProfilesOn ray c N a V → (∀ q ∈ Ω, ‖v q‖ ≤ Vcap) →
      ∀ θ q, q ∈ Ω →
        2*(|deriv (Angle.profile ℓ) θ| * ‖a q‖*‖fderivWithin ℝ φ Ω q‖) ≤ Alead := by
  let C := 64*Real.exp 6*(4480*(4:ℝ)^10)*B^3
  have small : ∀ᶠ X : ℝ in atTop, 2*Real.exp (-(1/4:ℝ)*X^(1/4:ℝ)) ≤ ε/8 := by
    have limit := (stretched_exponential_dominates_power (by norm_num : (0:ℝ) < 1/4)
      (by norm_num : (0:ℝ) < 1/4) 0).const_mul 2
    simp only [Real.rpow_zero,one_mul,mul_zero] at limit
    exact (limit.eventually_lt_const (div_pos hε (by norm_num))).mono (fun _ h => h.le)
  filter_upwards [eventually_ge_atTop (1:ℝ),small,
    eventually_first_power_le_exp C (520+3*d) (by norm_num : (0:ℝ) < 1/2),
    eventually_first_power_le_exp B d zero_lt_one] with X hX hSmall hCost hFlow
  intro z ℓ μ S K Vcap v ray hμ hμ₁ hS₁ hK hKcap hV₀ hVcap hTheta hS hChild D Alead r Ω φ
  have amplitude : Alead ≤ μ*Real.exp ((3/2:ℝ)*z) := by
    calc
      _ ≤ μ*Real.exp z*(C*X^(520+3*d)) := ray.leading_radial_coefficient_le_polynomial
        hμ.le hX hB hK hKcap hV₀ hVcap hTheta hS hChild
      _ ≤ μ*Real.exp z*Real.exp ((1/2:ℝ)*z) := mul_le_mul_of_nonneg_left hCost (by positivity)
      _ = _ := by rw [mul_assoc,← Real.exp_add,show z+(1/2:ℝ)*z = (3/2:ℝ)*z by ring]
  have support : 2*r ≤ Real.exp (-7*z) := by
    calc
      _ = ℓ*K := by dsimp only [r]; ring
      _ ≤ ℓ*Real.exp z := mul_le_mul_of_nonneg_left
        (hKcap.trans (by simpa only [one_mul] using hFlow)) (Real.exp_nonneg _)
      _ = _ := by dsimp only [ℓ]; rw [← Real.exp_add]; congr 1; ring
  have a₀ : 0 ≤ Alead := by dsimp only [Alead]; positivity [D.child_nonneg,D.ray_scale_pos,D.epsilon_pos]
  refine ⟨a₀,support,(first_packet_leading_radial_budget
    (Real.rpow_nonneg (zero_le_one.trans hX) _) hμ hμ₁ ray.time_pos.le
    ((show μ*(S/μ) = S by field_simp).trans_le hS₁)
    (by dsimp only [r,ℓ]; positivity) a₀ support amplitude).trans (ENNReal.ofReal_le_ofReal hSmall),?_⟩
  intro c N a V hProfiles hV θ q hq
  exact (mul_le_mul_of_nonneg_left (ray.leading_fast_derivative_le hμ (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (Real.rpow_nonneg (zero_le_one.trans hX) _))) (zero_lt_one.trans_le hK)
    hProfiles hV θ q hq) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by dsimp only [Alead]; ring)

end ChaplyginBlowup.Seed
