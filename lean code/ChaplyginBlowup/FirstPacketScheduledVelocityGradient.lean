import ChaplyginBlowup.PacketSpatialGradientAtCommonCost
import ChaplyginBlowup.FirstPacketPhysicalLeadingHessianAtMach
import ChaplyginBlowup.FirstPacketCommonPrimitiveScale
import ChaplyginBlowup.FirstPacketHessianCoefficientAtMach
import ChaplyginBlowup.OuterSeedFirstRayPhaseMargin

/-! The spatial velocity Jacobian of the scheduled finite first packet.
The principal matrix is evaluated on the same physical slice as the
finite sum. The remaining matrix costs one inverse frequency. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic EulerPacketMovingFrame
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 13000000 in
theorem eventually_first_packet_finite_velocity_gradient_at_mach
    (N : ℕ) (hN : 1 ≤ N) {Rm L Cf Cprofile : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let G := 1+(1+Rm)*Real.log (X^L)
      let K := Real.exp (Cf*G)
      let ℓ := Real.exp (-8*z)
      let freq := outerLayerFrequency z 0
      let Y := Real.exp (z^(3/2:ℝ)/4)
      ∀ {u : Flow} (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
        T ≤ 6*X^(-(498:ℝ))/μ → ray.data.Θ ≤ 4*X^2 →
        ray.data.σ = Real.sqrt ((X^2)⁻¹) → ray.data.hchild = outerShearSize z 1 →
        let I := Icc (0:ℝ) T
        let X₀ (w : SpaceTime) := ray.maps w.1 w.2
        let Y₀ (w : SpaceTime) := (ray.maps w.1).symm w.2
        let m (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint n₀
        let φ (w : SpaceTime) := innerSL ℝ n₀ (Y₀ w)
        let c (w : SpaceTime) := (u.ρ w.1 w.2)⁻¹
        let v := Function.uncurry u.v
        let old (w : SpaceTime) : SoundState := (v w,c w)
        ∀ {R U : ℝ} {amp : I → ℝ} {a : SpaceTime → Space} {profiles : ℕ → SoundProfile},
          FirstOuterPacketLeadingProfilesOn ray c N a profiles →
          ∀ P : ClosedSoundProfilePrefix T (5/4) R N N X₀ m (Metric.closedBall 0 (ℓ/2)) old φ amp
            (fun w => (Angle.profile ℓ w.2 • a w.1,0)),
          P.CommonCostBound U U → U ≤ Cprofile*z →
          (∀ t, 0 < amp t ∧ amp t ≤ 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀) →
          let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
          let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
          ∀ (t : I) (x : Space),
            let s := deriv (Angle.profile ℓ) (freq*φ (t,x))
            let fast := (innerSL ℝ (m (t,x))).smulRight (s • a (t,x))
            ‖velocityJacobian (Prod.fst ∘ Z) (t,x)-velocityJacobian v (t,x)-fast‖ ≤ Y/freq ∧
              ‖fast‖ ≤ (64*Real.exp 6+1)*μ*outerShearSize z 1 := by
  obtain ⟨Ep,hEp,primitive⟩ := exists_first_packet_common_primitive_exponent
    (Cw := 0) (Cpacket := 0) (Cder := 0) (Bparent := 0) hRm hL hCf le_rfl le_rfl le_rfl le_rfl
  let D := max Ep Cprofile
  let C := 20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖
  have oneD : 1 ≤ D := hEp.trans (le_max_left _ _)
  have oneC : 1 ≤ C := by
    dsimp only [C]
    linarith only [Nat.cast_nonneg (α := ℝ) N,norm_nonneg soundFibreEquiv.symm.toContinuousLinearMap]
  obtain ⟨z₀,_,quarter⟩ := eventually_firstPacket_hessian_coefficient_fits_quarter_scale (C*D) 1 zero_lt_one
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0)
    (mul_pos hRm (zero_lt_one.trans_le hL)))
  have growZ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  filter_upwards [grow.eventually (eventually_ge_atTop (7:ℝ)),growZ.eventually (eventually_ge_atTop z₀),
    grow.eventually eventually_first_packet_ray_early_factor_le_one,
    Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with μ hX large early hμI
  intro X z S T G K ℓ freq Y u ray window theta sigma height I X₀ Y₀ m φ c v old
    R U amp a profiles leading P cost prefixPrice amplitude V Z t x s fast
  have hz : 1 ≤ z := Real.one_le_rpow ((by norm_num : (1:ℝ) ≤ 7).trans hX) (by norm_num)
  have hℓ₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hz])
  obtain ⟨_,_,_,phaseCost,_,_,_,_,_,peakCost,_⟩ := primitive hμI.1 hμI.2 ray hX window theta height
  have widen := mul_le_mul_of_nonneg_right (le_max_left Ep Cprofile) (zero_le_one.trans hz)
  have useCost := prefixPrice.trans (mul_le_mul_of_nonneg_right (le_max_right Ep Cprofile) (zero_le_one.trans hz))
  have peak := peakCost.trans (Real.exp_le_exp.mpr widen)
  have phaseCap : K ≤ Real.exp (D*z) := Real.exp_le_exp.mpr (phaseCost.trans widen)
  have hDz := one_le_mul_of_one_le_of_one_le oneD hz
  have scale := one_le_mul_of_one_le_of_one_le oneC hDz
  have oneE := Real.one_le_exp (zero_le_one.trans scale)
  have atFreq := quarter z large 0
  have hf : 1 ≤ freq := (show (1:ℝ) ≤ Y^4 from one_le_pow₀ atFreq.1).trans_eq atFreq.2.1
  have pay : 12*(Real.exp (C*(D*z)))^2 ≤ Y := atFreq.2.2.2.2 scale (mul_assoc C D z).symm.le
    (mul_le_mul (by norm_num : (12:ℝ) ≤ 103) (pow_le_pow_right₀ oneE (by decide : 2 ≤ 7))
      (sq_nonneg _) (by norm_num))
  have covector := (ray.closed_material_phase n₀).2.2.2.1 t x
  have hm : ‖fderiv ℝ (fun y => φ (t,y)) x‖ ≤ K := by
    rw [covector.fderiv,innerSL_apply_norm]
    exact (ray.closed_phase_normal_bounds (Real.exp_pos _) t x).2
  have dv : DifferentiableAt ℝ (fun y => v (t,y)) x :=
    (ray.smooth_velocity.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun y => ⟨t.property,mem_univ y⟩)).differentiable (by simp) x
  have tail := P.spatial_velocity_gradient_at_common_cost ray.time_pos hN hf amplitude hDz peak
    (cost.mono useCost useCost) phaseCap pay t x dv covector.differentiableAt
    ((Angle.profile_smooth (Real.exp_pos _) hℓ₁).differentiable (by simp) _) hm
  have gate : 8232*Real.exp 9*ray.data.Θ^5*Real.exp (-(1/(4*ray.data.σ))) ≤ 1 := by
    rw [sigma]
    exact early _ ray.data.Theta_pos.le theta
  have principal := (leading.physical_leading_enthalpy_hessian_bounds hμI.1 (Real.exp_pos _) hℓ₁ gate t x
    (freq*φ (t,x))).1
  have atX : fderiv ℝ (fun y => φ (t,y)) x = innerSL ℝ (m (t,x)) := covector.fderiv
  constructor
  · change ‖velocityJacobian (Prod.fst ∘ Z) (t,x)-velocityJacobian v (t,x)-
        (innerSL ℝ (m (t,x))).smulRight (s • a (t,x))‖ ≤ Y/freq
    rw [← atX]
    exact tail
  · dsimp only [fast]
    rw [norm_smulRight_apply,innerSL_apply_norm,norm_smul,Real.norm_eq_abs,mul_comm ‖m (t,x)‖,← height]
    exact principal

end ChaplyginBlowup.Seed
