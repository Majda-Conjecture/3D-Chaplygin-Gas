import ChaplyginBlowup.FirstPacketFiniteSoundAndEnthalpyHessian
import ChaplyginBlowup.FirstPacketPhysicalParentHessianInputs
import ChaplyginBlowup.FirstPacketCommonPrimitiveScale
import ChaplyginBlowup.FirstPacketHessianCoefficientAtMach
import ChaplyginBlowup.OuterSeedActualFirstRay
import ChaplyginBlowup.OuterSeedFirstRayAmplitude

/-! The original closed finite packet at its actual first frequency. The
sound jets and the coefficient of the enthalpy error fit in a quarter power
of that frequency on the same physical parent and particle maps. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray EulerPacketMovingFrame
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 11000 in
set_option maxHeartbeats 28000000 in
theorem eventually_first_packet_finite_sound_and_enthalpy_error_at_mach
    (N : ℕ) (hN : 2 ≤ N) {Rm L Cf Cw Ct Cprofile : ℝ}
    (hRm : 0 < Rm) (hL : 1 ≤ L) (hCf : 0 ≤ Cf) (hCw : 0 ≤ Cw) (hCt : 0 ≤ Ct) :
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
      let Yq := Real.exp (z^(3/2:ℝ)/4)
      ∀ {Rseed R U : ℝ} {bParent : ℕ} {u : Flow}
        (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
        1 ≤ Rseed → T < Tseed → ray.data.Θ ≤ 4*X^2 →
        ray.data.hchild = outerShearSize z 1 →
        FirstOuterSeedState true T Tseed (X^L) Rseed G bParent u (Cw*G) →
        FirstOuterRayVelocityNormalTimeClass ray (Ct*G) →
        let I := Icc (0:ℝ) T
        let slab := I ×ˢ (univ : Set Space)
        let X₀ (w : SpaceTime) := ray.maps w.1 w.2
        let Y₀ (w : SpaceTime) := (ray.maps w.1).symm w.2
        let m (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint n₀
        let φ (w : SpaceTime) := innerSL ℝ n₀ (Y₀ w)
        let c (w : SpaceTime) := (u.ρ w.1 w.2)⁻¹
        let v := Function.uncurry u.v
        let old (w : SpaceTime) : SoundState := (v w,c w)
        ∀ {amp : I → ℝ} {a : SpaceTime → Space}
          (P : ClosedSoundProfilePrefix T (5/4) R N N X₀ m (Metric.closedBall 0 (ℓ/2))
            old φ amp (fun w => (Angle.profile ℓ w.2 • a w.1,0))),
          P.CommonCostBound U U → U ≤ Cprofile*z →
          (∀ t, 0 < amp t ∧ amp t ≤ 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀) →
          ContDiffOn ℝ ∞ a slab →
          (∀ (t : I) x θ, (P.oscillation 2 ((t,x),θ)).snd =
            (2*⟪m (t,x),velocityJacobian v (t,x) (a (t,x))⟫_ℝ/(c (t,x)*‖m (t,x)‖^2))*
              normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) θ) →
          let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
          let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
          let H (s : Space → ℝ) (x : Space) := fderiv ℝ (gradient (fun y => (1-(s y)^2)/2)) x
          ∃ tail soundCap : ℝ, 0 ≤ tail ∧ tail ≤ Yq ∧ 0 ≤ soundCap ∧ soundCap ≤ Yq ∧
            ∀ (t : I) x,
              let base (y : Space) := c (t,y)
              let sound (y : Space) := (Z (t,y)).snd
              let fast := leadingPacketEnthalpyHessian (m (t,x)) 1
                (⟪m (t,x),velocityJacobian v (t,x) (a (t,x))⟫_ℝ*deriv (Angle.profile ℓ) (freq*φ (t,x)))
              |sound x-base x| ≤ soundCap*(freq^2)⁻¹ ∧
              ‖gradient (sound-base) x‖ ≤ soundCap*freq⁻¹ ∧
              |sound x| ≤ soundCap ∧ ‖gradient sound x‖ ≤ soundCap ∧
              ‖fderiv ℝ (gradient sound) x‖ ≤ soundCap ∧
              ∃ err : Space →L[ℝ] Space, H sound x-H base x = fast+err ∧
                ‖err‖ ≤ tail*(freq⁻¹+(freq^2)⁻¹) := by
  obtain ⟨price,hPrice,finite⟩ := exists_first_packet_sound_and_enthalpy_hessian_price N hN
  obtain ⟨Csp,hSp,spatial⟩ := exists_first_ray_parent_sound_and_phase_spatial_price
  obtain ⟨Ep,hEp,primitive⟩ := exists_first_packet_common_primitive_exponent
    (Cpacket := 0) (Cder := Csp) (Bparent := 0) hRm hL hCf (add_nonneg hCw hCt) le_rfl hSp le_rfl
  let A := max Cprofile Ep
  have hA : 1 ≤ A := hEp.trans (le_max_right _ _)
  let D := price*A+Ep+8+2*Real.pi
  have dCosts : price*A ≤ D ∧ Ep ≤ D ∧ 8 ≤ D ∧ 2*Real.pi ≤ D := by
    dsimp only [D]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [mul_nonneg (zero_le_one.trans hPrice) (zero_le_one.trans hA),hEp,Real.pi_pos]
  obtain ⟨z₀,_,quarter⟩ := eventually_firstPacket_hessian_coefficient_fits_quarter_scale D 1 zero_lt_one
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0)
    (mul_pos hRm (zero_lt_one.trans_le hL)))
  have growZ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  filter_upwards [grow.eventually (eventually_ge_atTop (7:ℝ)),growZ.eventually (eventually_ge_atTop z₀),
    Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with μ hX large hμI
  intro X z S T Tseed G K ℓ freq Yq Rseed R U bParent u ray hR window theta child state times
    I slab X₀ Y₀ m φ c v old amp a P cost prefixPrice amplitude smoothA second V Z H
  have hz : 1 ≤ z := Real.one_le_rpow ((by norm_num : (1:ℝ) ≤ 7).trans hX) (by norm_num)
  obtain ⟨hG,_,_,_,_,_,derivativePrice,_,_,peakPrice,_⟩ := primitive hμI.1 hμI.2 ray hX window.le theta child
  let E := Real.exp (D*z)
  have hDz : 1 ≤ D*z := one_le_mul_of_one_le_of_one_le ((by norm_num : (1:ℝ) ≤ 8).trans dCosts.2.2.1) hz
  have oneE : 1 ≤ E := Real.one_le_exp (zero_le_one.trans hDz)
  have widen {s : ℝ} (hs : s ≤ D) : Real.exp (s*z) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (zero_le_one.trans hz))
  have hK : 1 ≤ K := Real.one_le_exp (mul_nonneg hCf (zero_le_one.trans hG))
  have hOld : ContDiffOn ℝ ∞ old slab :=
    state.parent.smooth.mono (prod_mono (Icc_subset_Icc_right window.le) Subset.rfl)
  obtain ⟨graph,sound⟩ := spatial ray hK hR (mul_nonneg hCw (zero_le_one.trans hG))
    (mul_nonneg hCt (zero_le_one.trans hG)) state.weighted hOld times
  have primitiveSpatial : Csp*(1+Real.log (1+T)+Cf*G+(Cw+Ct)*G) ≤ Ep*z := derivativePrice
  have parentPrice : Real.exp (Csp*(1+Real.log (1+T)+Real.log K+Cw*G+Ct*G)) ≤ E :=
    (Real.exp_le_exp.mpr (by simpa only [K,Real.log_exp,add_mul,add_assoc] using primitiveSpatial)).trans (widen dCosts.2.1)
  have arrayPrice : Real.exp (price*(A*z)) ≤ E := by
    rw [← mul_assoc]
    exact widen dCosts.1
  have peak := peakPrice.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_max_right Cprofile Ep) (zero_le_one.trans hz)))
  have useCost := prefixPrice.trans (mul_le_mul_of_nonneg_right (le_max_left Cprofile Ep) (zero_le_one.trans hz))
  have periodPrice : 2*Real.pi ≤ E := (dCosts.2.2.2.trans (le_mul_of_one_le_right
    ((by norm_num : (0:ℝ) ≤ 8).trans dCosts.2.2.1) hz)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have widthPrice : ℓ⁻¹ ≤ E := by
    calc
      ℓ⁻¹ = Real.exp (8*z) := by dsimp only [ℓ]; rw [← Real.exp_neg]; congr 1; ring
      _ ≤ E := widen dCosts.2.2.1
  have atFrequency := quarter z large 0
  have hf : 1 ≤ freq := (show (1:ℝ) ≤ Yq^4 from one_le_pow₀ atFrequency.1).trans_eq atFrequency.2.1
  have tailPaid : 103*E^7 ≤ Yq := atFrequency.2.2.2.2 hDz le_rfl le_rfl
  have soundPaid : 15*E^4 ≤ Yq := (mul_le_mul (by norm_num : (15:ℝ) ≤ 103)
    (pow_le_pow_right₀ oneE (by decide : 4 ≤ 7)) (pow_nonneg (zero_le_one.trans oneE) 4) (by norm_num)).trans tailPaid
  obtain ⟨sφ,sm,_,covector,_,_,normalNonzero⟩ := ray.closed_material_phase n₀
  have frame : n₀ ≠ 0 := by
    rw [first_outer_phase_normal_eq_axis_two]
    exact norm_pos_iff.mp (by simp [axis,PiLp.norm_single])
  have nonzero (w : SpaceTime) (hw : w ∈ slab) : c w ≠ 0 ∧ m w ≠ 0 :=
    ⟨inv_ne_zero (state.parent.solves.positiveRho w.1 ⟨hw.1.1,hw.1.2.trans_lt window⟩ w.2).ne',
      normalNonzero frame w hw⟩
  have form := finite P ray.time_pos hf (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith only [hz]))
    (cost.mono useCost useCost) amplitude peak arrayPrice periodPrice widthPrice hOld.fst hOld.snd smoothA sm sφ
    nonzero (fun t x => (hasGradientAt_iff_hasFDerivAt.mpr (covector t x)).gradient.symm) second
    (fun t x i hi h₂ => (graph t x i hi h₂).trans (pow_le_pow_left₀ (Real.exp_nonneg _) parentPrice i))
    (fun t x => ⟨(sound t x).1.trans parentPrice,(sound t x).2.1.trans parentPrice,(sound t x).2.2.trans parentPrice⟩)
  exact ⟨103*E^7,15*E^4,by positivity,tailPaid,by positivity,soundPaid,form⟩

end ChaplyginBlowup.Seed
