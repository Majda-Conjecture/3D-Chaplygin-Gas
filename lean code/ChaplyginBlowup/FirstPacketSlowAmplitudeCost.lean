import ChaplyginBlowup.FirstPacketAmplitudeFromCylinder
import ChaplyginBlowup.SoundProfileClosedNewtonResidualCost

/-! The actual first cylinder arrays supply one slow amplitude derivative
budget, independent of which finite prefix later uses that amplitude. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

/-- Choose the cost before the ray and truncation. The given cylinder
family is used to bound the unique amplitude of every actual family. -/
theorem exists_first_packet_slow_amplitude_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ S ℓ K aw Rw Λ : ℝ} {N : ℕ} {v : SpaceTime → Space},
      ∀ (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hμ : 0 ≤ μ)
        (_hℓ : 0 < ℓ) (_hℓ₁ : ℓ ≤ 1) (_hΛ : 1 ≤ Λ) {c : SpaceTime → ℝ},
      μ*(8*Real.exp 6*ℓ*ray.data.hchild/ray.data.s₀) ≤ Real.exp Λ →
      FirstOuterPacketCylinderWordBounds ray hμ c N aw Rw Λ →
      ∀ {N' : ℕ} {c' : SpaceTime → ℝ} {a' : SpaceTime → Space} {V' : ℕ → SoundProfile},
      FirstOuterPacketLeadingProfilesOn ray c' N' a' V' →
      ∀ z ∈ Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space),
        ‖fderivWithin ℝ a' (Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)) z‖ ≤ Real.exp (C*Λ) := by
  refine ⟨66000+‖soundFibreEquiv.symm.toContinuousLinearMap‖+
    ‖soundFibreEquiv.toContinuousLinearMap‖,by positivity,?_⟩
  intro μ S ℓ K aw Rw Λ N v ray hμ hℓ hℓ₁ hΛ c hAmp cylinder N' c' a' V' profiles' z hz
  rcases cylinder with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,profiles,hg,hg₀,hH,hr,hA,cost,jets⟩
  let ampMax := 8*Real.exp 6*ℓ*ray.data.hchild/ray.data.s₀
  let B (m : ℕ) := ampMax*(‖soundFibreEquiv.toContinuousLinearMap‖*(μ*H)*weight m A r)
  have actual := ray.closed_amplitude_derivative_le_of_cylinder hℓ hℓ₁ profiles B
    (fun t k hk m y => by
      simpa only [B,ampMax,ray.amplitude_radius] using
        (jets t k (hk.trans (by decide)) m).2.2.2.2.2.1 y) z hz
  rw [fderivWithin_congr' (ray.leading_amplitude_eqOn hℓ hℓ₁ profiles' profiles) hz]
  apply actual.trans
  have parameters : H ≤ Real.exp Λ ∧ r ≤ Real.exp Λ ∧ A ≤ Λ :=
    ⟨(Real.log_le_iff_le_exp (zero_lt_one.trans_le hH)).mp
        (by linarith only [cost,Real.log_nonneg hr,hA]),
      (Real.log_le_iff_le_exp (zero_lt_one.trans_le hr)).mp
        (by linarith only [cost,Real.log_nonneg hH,hA]),
      by linarith only [cost,Real.log_nonneg hH,Real.log_nonneg hr]⟩
  have weightCap (m : ℕ) (hm : m ≤ 2) : weight m A r ≤ Real.exp (65542*Λ) :=
    (weight_le_exp_of_parameter_bounds hΛ parameters.2.2 (zero_le_one.trans hr) parameters.2.1 m).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by interval_cases m <;> norm_num) (zero_le_one.trans hΛ)))
  have constantCap {c : ℝ} (hc : 0 ≤ c) : c ≤ Real.exp (c*Λ) :=
    (le_mul_of_one_le_right hc hΛ).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have weights : weight 1 A r+3*weight 2 A r ≤ Real.exp (65546*Λ) := calc
    _ ≤ 4*Real.exp (65542*Λ) := by linarith only [weightCap 1 (by decide),weightCap 2 le_rfl]
    _ ≤ Real.exp (4*Λ)*Real.exp (65542*Λ) :=
      mul_le_mul_of_nonneg_right (constantCap (by norm_num : (0:ℝ) ≤ 4)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have nonneg : 0 ≤ ampMax ∧ 0 ≤ weight 1 A r+3*weight 2 A r := by
    dsimp only [ampMax,weight]
    constructor <;> positivity [ray.data.child_nonneg,ray.data.ray_scale_pos]
  have coefficient : ‖soundFibreEquiv.symm.toContinuousLinearMap‖ *
      ‖soundFibreEquiv.toContinuousLinearMap‖*(μ*ampMax)*H ≤
      Real.exp ((2+‖soundFibreEquiv.symm.toContinuousLinearMap‖+
        ‖soundFibreEquiv.toContinuousLinearMap‖)*Λ) := calc
    _ ≤ Real.exp (‖soundFibreEquiv.symm.toContinuousLinearMap‖*Λ) *
        Real.exp (‖soundFibreEquiv.toContinuousLinearMap‖*Λ)*Real.exp Λ*Real.exp Λ :=
      mul_le_mul (mul_le_mul
        (mul_le_mul (constantCap (norm_nonneg _)) (constantCap (norm_nonneg _))
          (norm_nonneg _) (Real.exp_nonneg _)) hAmp (mul_nonneg hμ nonneg.1) (by positivity))
        parameters.1 (zero_le_one.trans hH) (by positivity)
    _ = _ := by rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]; congr 1; ring
  calc
    _ = ℓ*(‖soundFibreEquiv.symm.toContinuousLinearMap‖ *
        ‖soundFibreEquiv.toContinuousLinearMap‖*(μ*ampMax)*H*(weight 1 A r+3*weight 2 A r)) := by
      dsimp only [B]
      ring
    _ ≤ ‖soundFibreEquiv.symm.toContinuousLinearMap‖ *
        ‖soundFibreEquiv.toContinuousLinearMap‖*(μ*ampMax)*H*(weight 1 A r+3*weight 2 A r) :=
      mul_le_of_le_one_left (mul_nonneg (by positivity [nonneg.1]) nonneg.2) hℓ₁
    _ ≤ Real.exp ((2+‖soundFibreEquiv.symm.toContinuousLinearMap‖+
        ‖soundFibreEquiv.toContinuousLinearMap‖)*Λ)*Real.exp (65546*Λ) :=
      mul_le_mul coefficient weights nonneg.2 (Real.exp_nonneg _)
    _ = Real.exp ((65548+‖soundFibreEquiv.symm.toContinuousLinearMap‖+
        ‖soundFibreEquiv.toContinuousLinearMap‖)*Λ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hΛ))

end ChaplyginBlowup.Seed
