import ChaplyginBlowup.FirstPacketLowAmplitudeBounds
import ChaplyginBlowup.FirstRayActivationCostAtScale

/-! The actual first-wave low coefficients fit one exponential budget
chosen before the Mach parameter, truncation order and new frequency. -/

noncomputable section
open Set ContinuousLinearMap EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- Unit normalization is read from the same initialized physical flow. -/
theorem FirstOuterRayPhysicalFlow.initial_phase_unit
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (ξ : Metric.closedBall (0:Space) ℓ) : ‖ray.data.r ξ ray.data.t₀‖ = 1 := by
  have initial := ray.phaseNormal ⟨0,⟨le_rfl,ray.time_pos.le⟩⟩ ξ
  have initial_eq : ray.data.r ξ 0 = n₀ := by
    simpa only [mul_zero,
      transportedPhaseCovector_initial (X := fun z => ray.maps z.1 z.2) ray.initial] using initial
  rw [ray.start,initial_eq,first_outer_phase_normal_eq_axis_two,axis,PiLp.norm_single,norm_one]

/-- The denominator in the amplitude cap is fixed by the actual initial ray. -/
theorem FirstOuterRayPhysicalFlow.initial_scale_lower
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) :
    (1:ℝ)/2 ≤ ray.data.s₀ := by
  exact PhysicalGeometryData.initial_scale_lower_of_unit ray.data
    (by simpa only [PhysicalGeometryData.time,physicalTime,mul_zero,add_zero] using
      ray.data.time_mem ⟨le_rfl,ray.data.horizon_pos.le⟩)
    ray.data.center (ray.initial_phase_unit ray.data.center)

/-- One low exponent pays the actual first amplitude and phase caps,
including the separated fast coefficient, before any finite prefix is chosen. -/
theorem exists_first_packet_low_coefficient_exponent
    {Cflow Cvel : ℝ} (hCflow : 0 ≤ Cflow) (hCvel : 0 ≤ Cvel) :
    ∃ E : ℝ, 1 ≤ E ∧ Cvel ≤ E ∧ ∀ {μ S ℓ K X z Vcap : ℝ} {v : SpaceTime → Space},
      ∀ ray : FirstOuterRayPhysicalFlow μ S ℓ K v,
      0 < μ → μ ≤ 1 → 0 < ℓ → ℓ ≤ 1 → 1 ≤ z → z^4 = X → 1 ≤ K →
      Real.log K ≤ Cflow*z → 0 ≤ Vcap → Vcap ≤ Real.exp (Cvel*z) →
      ray.data.Θ ≤ 4*X^2 → (X^(498:ℕ))⁻¹ ≤ S → ray.data.hchild = Real.exp z →
      let D := ray.data
      let A := μ*(8*Real.exp 6*ℓ*D.hchild/D.s₀)*(560*D.Θ^10/D.ε)
      let Dφ := K*(1+Vcap)
      0 ≤ A ∧ A ≤ Real.exp (E*z) ∧ 1 ≤ Dφ ∧ Dφ ≤ Real.exp (E*z) ∧
        ℓ⁻¹*A*Dφ ≤ Real.exp (E*z) := by
  let G := 2088+Real.log (4480*(4:ℝ)^10)+2*Cflow+Real.log 16
  have hG : 7+Real.log 16+Cflow ≤ G := by
    dsimp only [G]
    linarith only [hCflow,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4480*4^10)]
  refine ⟨2*G+Cvel+1,by linarith only [hG,hCflow,hCvel,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)],
    by linarith only [hG,hCflow,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)],?_⟩
  intro μ S ℓ K X z Vcap v ray hμ hμ₁ hℓ hℓ₁ hz hX hK hLogK hV₀ hV hTheta hS hChild D A Dφ
  have gram : K^2*(560*D.Θ^10/D.ε) ≤ Real.exp (G*z) :=
    (ChaplyginBlowup.Ray.PhysicalGeometryData.first_activation_and_gram_le_exp D
      hz hX hK hCflow hLogK hTheta hS ray.start ray.horizon
      (by simpa only [PhysicalGeometryData.time,physicalTime,mul_zero,add_zero] using
        D.time_mem ⟨le_rfl,D.horizon_pos.le⟩)
      (ray.initial_phase_unit D.center) (ray.amplitude_radius.trans_le hℓ₁) hChild).2.1
  have amplitude : 8*Real.exp 6*D.hchild/D.s₀ ≤ Real.exp (G*z) := by
    have raw : 8*Real.exp 6*D.hchild/D.s₀ ≤ 16*Real.exp 6*Real.exp z := by
      rw [hChild]
      apply (div_le_iff₀ D.ray_scale_pos).mpr
      calc
        _ = (16*Real.exp 6*Real.exp z)*((1:ℝ)/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ray.initial_scale_lower (by positivity)
    calc
      _ ≤ 16*Real.exp 6*Real.exp z := raw
      _ = Real.exp (Real.log 16+6+z) := by
        rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 16)]
      _ ≤ Real.exp ((7+Real.log 16)*z) := Real.exp_le_exp.mpr (by
        nlinarith only [hz,le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)) hz])
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by linarith only [hG,hCflow]) (zero_le_one.trans hz))
  have velocity : 1+Vcap ≤ Real.exp ((Cvel+1)*z) := by
    calc
      _ ≤ 2*Real.exp (Cvel*z) := by
        linarith only [hV,Real.one_le_exp (mul_nonneg hCvel (zero_le_one.trans hz))]
      _ ≤ Real.exp z*Real.exp (Cvel*z) := mul_le_mul_of_nonneg_right
        ((show (2:ℝ) ≤ z+1 by linarith only [hz]).trans (Real.add_one_le_exp z)) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have fast : ℓ⁻¹*A*Dφ ≤ Real.exp ((2*G+Cvel+1)*z) := by
    have g₀ : 0 ≤ 560*D.Θ^10/D.ε := by positivity [D.epsilon_pos]
    have gK : K*(560*D.Θ^10/D.ε) ≤ Real.exp (G*z) :=
      (mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith only [hK]) g₀).trans gram
    calc
      _ = (ℓ⁻¹*ℓ)*(μ*((8*Real.exp 6*D.hchild/D.s₀)*
          (K*(560*D.Θ^10/D.ε))*(1+Vcap))) := by dsimp only [A,Dφ]; ring
      _ = μ*((8*Real.exp 6*D.hchild/D.s₀)*(K*(560*D.Θ^10/D.ε))*(1+Vcap)) := by
        rw [inv_mul_cancel₀ hℓ.ne',one_mul]
      _ ≤ (8*Real.exp 6*D.hchild/D.s₀)*(K*(560*D.Θ^10/D.ε))*(1+Vcap) :=
        mul_le_of_le_one_left (by positivity [D.child_nonneg,D.ray_scale_pos]) hμ₁
      _ ≤ Real.exp (G*z)*Real.exp (G*z)*Real.exp ((Cvel+1)*z) :=
        mul_le_mul (mul_le_mul amplitude gK (by positivity) (Real.exp_nonneg _)) velocity
          (by linarith only [hV₀]) (by positivity)
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have phase : 1 ≤ Dφ ∧ Dφ ≤ Real.exp ((2*G+Cvel+1)*z) := by
    refine ⟨one_le_mul_of_one_le_of_one_le hK (by linarith only [hV₀]),?_⟩
    have k : K ≤ Real.exp (Cflow*z) := by
      simpa only [Real.exp_log (zero_lt_one.trans_le hK)] using Real.exp_le_exp.mpr hLogK
    calc
      _ ≤ Real.exp (Cflow*z)*Real.exp ((Cvel+1)*z) :=
        mul_le_mul k velocity (by linarith only [hV₀]) (Real.exp_nonneg _)
      _ = Real.exp ((Cflow+Cvel+1)*z) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by linarith only [hG,hCflow,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)])
        (zero_le_one.trans hz))
  have a₀ : 0 ≤ A := by dsimp only [A]; positivity [D.child_nonneg,D.ray_scale_pos,D.epsilon_pos]
  exact ⟨a₀,((le_mul_of_one_le_left a₀ ((one_le_inv₀ hℓ).mpr hℓ₁)).trans
    (le_mul_of_one_le_right (mul_nonneg (inv_nonneg.mpr hℓ.le) a₀) phase.1)).trans fast,
    phase.1,phase.2,fast⟩

end ChaplyginBlowup.Seed
