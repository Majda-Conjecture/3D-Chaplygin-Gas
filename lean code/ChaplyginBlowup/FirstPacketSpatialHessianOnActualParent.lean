import ChaplyginBlowup.FirstPacketFiniteEnthalpyErrorAtMach
import ChaplyginBlowup.FirstPacketPhysicalLeadingHessianAtMach
import ChaplyginBlowup.FirstPacketRayJacobianAtSeedScale
import ChaplyginBlowup.FirstPacketHessianMachBudget
import ChaplyginBlowup.FirstPacketPreparedTrialFromSpatialHessian
import ChaplyginBlowup.OuterMachQuarterFrequency

/-! Close the two spatial Hessian estimates of the first packet on the
original parent. The parent Mach constant and the numeric shear constant
are enlarged once, independently of the truncation order. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray EulerPacketMovingFrame
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 13000 in
set_option maxHeartbeats 36500000 in
theorem eventually_first_packet_spatial_hessian_on_actual_parent
    (N : ℕ) (hN : 2 ≤ N) {Rm L Cf Cw Ct Cprofile Dparent Ch η : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw) (hCt : 0 ≤ Ct)
    (hD : 0 ≤ Dparent) (hCh : 0 ≤ Ch) (hη : 0 < η) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let T := S/μ
      let Tseed := 6*X^(-(498:ℝ))/μ
      let G := 1+(1+Rm)*Real.log (X^L)
      let K := Real.exp (Cf*G)
      let ℓ := Real.exp (-8*z)
      let freq := outerLayerFrequency z 0
      let Pparent := Real.exp (Dparent*G)
      ∀ {Rseed R U Cinv C₁ : ℝ} {bLin bParent : ℕ} {u : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
        1 ≤ Rseed → T < Tseed → ray.data.targetTime = outerSlowWidth z 0 →
        ray.data.Θ ≤ 4*X^2 → ray.data.σ = Real.sqrt ((X^2)⁻¹) → ray.data.hchild = outerShearSize z 1 →
        SeedMachEnthalpyHessianBound Tseed μ X Ch u →
        FirstOuterSeedState true T Tseed (X^L) Rseed G bParent u (Cw*G) →
        FirstOuterRayVelocityNormalTimeClass ray (Ct*G) →
        FirstOuterSeedParentInverseBudget bLin u T G Cw Cf Cinv C₁ Pparent →
        let I := Icc (0:ℝ) T
        let X₀ (w : SpaceTime) := ray.maps w.1 w.2
        let Y₀ (w : SpaceTime) := (ray.maps w.1).symm w.2
        let m (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint n₀
        let φ (w : SpaceTime) := innerSL ℝ n₀ (Y₀ w)
        let c (w : SpaceTime) := (u.ρ w.1 w.2)⁻¹
        let v := Function.uncurry u.v
        let old (w : SpaceTime) : SoundState := (v w,c w)
        ∀ {amp : I → ℝ} {a : SpaceTime → Space} {leading : ℕ → SoundProfile}
          (_ : FirstOuterPacketLeadingProfilesOn ray c N a leading)
          (P : ClosedSoundProfilePrefix T (5/4) R N N X₀ m (Metric.closedBall 0 (ℓ/2))
            old φ amp (fun w => (Angle.profile ℓ w.2 • a w.1,0))),
          P.CommonCostBound U U → U ≤ Cprofile*z →
          (∀ t, 0 < amp t ∧ amp t ≤ 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀) →
          (∀ (t : I) x θ, (P.oscillation 2 ((t,x),θ)).snd =
            (2*⟪m (t,x),velocityJacobian v (t,x) (a (t,x))⟫_ℝ/(c (t,x)*‖m (t,x)‖^2))*
              normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) θ) →
          let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
          let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
          FirstPacketSpatialHessianBounds T μ X z (max Ch 96) η Z := by
  have hM := mul_pos hRm (zero_lt_one.trans_le hL)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hM)
  filter_upwards [eventually_first_packet_finite_sound_and_enthalpy_error_at_mach N hN (Cprofile := Cprofile) hRm hL hCf hCw hCt,
    eventually_first_packet_physical_leading_hessian_at_mach hRm hL hD hη,
    grow.eventually eventually_first_packet_ray_early_factor_le_one,grow.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_outer_quarter_frequency_pays_mach_and_fixed_cost hM hη 0,self_mem_nhdsWithin]
      with μ finite signed early hX quarter hμ
  intro X z S T Tseed G K ℓ freq Pparent Rseed R U Cinv C₁ bLin bParent u ray hR window target theta sigma child
    parent state times inverse I X₀ Y₀ m φ c v old amp a leading profiles P cost coefficient amplitude second V Z
  have hp : 0 < μ := hμ
  have hx : 1 ≤ X := hX
  have hz : 1 ≤ z := Real.one_le_rpow hx (by norm_num)
  have width : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hz])
  let A := 64*Real.exp 6
  let d := 8232*Real.exp 9*ray.data.Θ^5*Real.exp (-(1/(4*ray.data.σ)))
  let lead := 2*μ^2*Real.exp z*(μ⁻¹*Pparent)*(ℓ*A+d)
  let Cstar := max Ch 96
  have ch : Ch ≤ Cstar := le_max_left _ _
  have shear : 96 ≤ Cstar := le_max_right _ _
  have hStar := hCh.trans ch
  have dSmall : d ≤ 1 := by simpa only [d,sigma] using early ray.data.Θ ray.data.Theta_pos.le theta
  have whole := profiles.first_packet_leading_hessian_absolute_at_seed_scale hp (zero_lt_one.trans_le hx)
    (Real.exp_pos _) width target theta dSmall
  obtain ⟨hLead,hTime,fastSigned⟩ := signed ray theta sigma child inverse
  obtain ⟨tail,soundCap,hTail,tailPaid,hSound,soundPaid,read⟩ :=
    finite ray hR window theta child state times P cost coefficient amplitude profiles.2.2.1 second
  obtain ⟨mach,hY,frequency,_,_,_⟩ := quarter 0
  have height : 1 ≤ Real.exp z := Real.one_le_exp (zero_le_one.trans hz)
  have scalar := first_packet_enthalpy_hessian_absolute_budget (Ch := Cstar) (Kgrad := Cstar)
    hp hx height hStar hY frequency mach tailPaid
  refine ⟨lead,tail,soundCap,hLead,hTime,hTail,tailPaid,hSound,soundPaid,?_⟩
  intro t x sound H
  let baseH := fderiv ℝ (gradient (fun y : Space => (1-(c (t,y))^2)/2)) x
  let fast := leadingPacketEnthalpyHessian (m (t,x)) 1
    (⟪m (t,x),velocityJacobian v (t,x) (a (t,x))⟫_ℝ*deriv (Angle.profile ℓ) (freq*φ (t,x)))
  obtain ⟨_,_,soundVal,soundGrad,soundHess,err,identity,errorBound⟩ := read t x
  have split : H-baseH = fast+err := identity
  have total : H = baseH+fast+err := (sub_eq_iff_eq_add.mp split).trans (by abel)
  have original := parent ⟨t.1,t.property.1,t.property.2.trans window.le⟩ x
  have absOld : ‖baseH‖ ≤ Cstar*μ^2*X^1000 := original.1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ch (sq_nonneg μ)) (pow_nonneg (zero_le_one.trans hx) 1000))
  have slow : ‖fast‖ ≤ 2*(96*(μ*X^1000))*((A+1)*μ*Real.exp z) := by
    simpa only [child,show outerShearSize z 1 = Real.exp z from rfl] using whole t x (freq*φ (t,x))
  have absFast : ‖fast‖ ≤ 2*(Cstar*(μ*X^1000))*((A+1)*μ*Real.exp z) := slow.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right shear
      (mul_nonneg hp.le (pow_nonneg (zero_le_one.trans hx) 1000))) zero_le_two)
      (by dsimp only [A]; positivity))
  have absH : ‖H‖ ≤ (Cstar+2*Cstar*(A+1)+2)*(μ^2*X^1000*Real.exp z) := calc
    ‖H‖ = ‖baseH+fast+err‖ := congrArg norm total
    _ ≤ ‖baseH‖+‖fast‖+‖err‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add absOld absFast) errorBound).trans (by simpa only [inv_pow] using scalar)
  refine ⟨soundVal,soundGrad,soundHess,absH,?_⟩
  intro q
  have fastQ : ⟪fast q,q⟫_ℝ ≤ lead*‖q‖^2 := (fastSigned profiles t x (freq*φ (t,x))).2.2 q
  have oldQ : ⟪baseH q,q⟫_ℝ ≤ (Cstar*μ^2)*‖q‖^2 := (original.2 q).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ch (sq_nonneg μ)) (sq_nonneg _))
  have errQ : ⟪err q,q⟫_ℝ ≤ (tail*(freq⁻¹+(freq^2)⁻¹))*‖q‖^2 :=
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (err.le_of_opNorm_le errorBound q)
      (norm_nonneg _))).trans_eq (by ring)
  calc
    ⟪H q,q⟫_ℝ = ⟪baseH q,q⟫_ℝ+⟪fast q,q⟫_ℝ+⟪err q,q⟫_ℝ := by rw [total]; simp only [add_apply,inner_add_left]
    _ ≤ _ := (add_le_add (add_le_add oldQ fastQ) errQ).trans_eq (by ring)

end ChaplyginBlowup.Seed
