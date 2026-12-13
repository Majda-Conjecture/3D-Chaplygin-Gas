import ChaplyginBlowup.SecondPacketTrialParentDerivatives
import ChaplyginBlowup.SoundProfileLeadingAmplitudeDerivative
import ChaplyginBlowup.SecondPacketScheduledHistoryCost
import ChaplyginBlowup.PreparedPacketVelocityCapFromCommonCost

/-! The actual second preparation keeps its fixed leading velocity
Jacobian bound. Only the slow and higher profiles use the frequency gate. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray EulerPacketMovingFrame

set_option maxRecDepth 17500 in
set_option maxHeartbeats 39000000 in
theorem eventually_second_packet_closed_velocity_cap (N : ℕ) (hN : 2 ≤ N)
    (Cflow Cnext CH Ecap : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) (hEcap : 0 ≤ Ecap) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ R Ucost Ugrad : ℝ}
      {old₀ : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
      {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst K (Function.uncurry old₀.flow.v)}
      {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → Sslow ≤ 1 →
      1 ≤ R → Bflow ≤ Cflow*(1+z^2) →
      ∀ (window : FirstChildOnNextPacketWindow child (Sslow/μ) Rold Bflow Cnext),
      FirstChildSecondCenterData child (Sslow/μ) Rold Bflow Cnext seedTime absolute budget ζ Φ →
      FirstChildSlowGradientOnWindow ray child →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let ℓ := Real.exp (-8*z^2)
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      ∀ {hτ : 0 < μ*child.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
      let d := Real.exp (-(z^4)/32)
      (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ d*D.targetSize) →
      (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ d*D.targetSize) →
      (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let leading (w : SpaceTime × ℝ) : SoundState := (Angle.profile ℓ w.2 • a w.1,0)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      ∀ {amp : I → ℝ} (P : ClosedSoundProfilePrefix T (5/4) R N N X normal
        (Metric.closedBall 0 (ℓ/2)) old φ amp leading),
      1 ≤ Ugrad → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → P.CommonCostBound Ucost Ugrad →
      let freq := outerLayerFrequency z 1
      let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
      let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
      let Jold := μ*((64*Real.exp 6+3)*outerShearSize z 1)
      let Jfast := 2*(64*Real.exp 6+1)*μ*outerShearSize z 2
      let Jcap := Jold+Jfast+1
      0 ≤ Jcap ∧
        ∀ (v : SpaceTime → Space), ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ Z) S →
        ∀ w ∈ S, ‖velocityJacobian v w‖ ≤ Jcap := by
  obtain ⟨Cd,hCd,derivatives⟩ := exists_second_packet_trial_parent_derivative_cost
  let Ca := 65549+‖soundFibreEquiv.symm.toContinuousLinearMap‖
  let Cs := 20+5*(N:ℝ)+‖soundFibreEquiv.symm.toContinuousLinearMap‖
  let Cder := Cd*(1+2*Cflow+Cnext)
  let C := 4+Ecap+Ca*Ecap+Angle.period+Cder
  have hCa : 0 ≤ Ca := by unfold Ca; positivity
  have hCder : 0 ≤ Cder := mul_nonneg hCd.le (by linarith only [hFlow,hNext])
  have hC : 4 ≤ C := by unfold C; linarith only [hEcap,mul_nonneg hCa hEcap,Angle.period_pos,hCder]
  have hCs : 0 ≤ Cs+7 := by unfold Cs; positivity
  filter_upwards [eventually_ge_atTop (max 1 ((Cs+7)*C)),
    eventually_second_packet_leading_radial_reserve Cnext CH 1 hNext zero_lt_one] with z large reserve
  intro μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ R Ucost Ugrad old₀ child ray Φ Ψ
    hμ hμ₁ mach slow hR flowCost window center grad T hT I S ℓ X Y m₀ normal φ same coeff
    hτ hn ξ u hu D F F₁ Q Q₁ geom d history early peak a leading Peak old amp P hUA hAU hCost peakCost
    amplitude common freq V Z Jold Jfast Jcap
  have hz : 1 ≤ z := (le_max_left _ _).trans large
  have z₀ := zero_le_one.trans hz
  have zz : 1 ≤ z^2 := one_le_pow₀ hz
  have hΓ : Cnext*(outerFastScale z 2)^(7/16:ℝ) ≤ Cnext*z^2 := by
    have h : (outerFastScale z 2)^(7/16:ℝ) = z^(7/4:ℝ) := by
      change ((z^2)^2)^(7/16:ℝ) = _
      rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul z₀]
      norm_num
    rw [h]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (7:ℝ)/4 ≤ 2)) hNext
  have Λ : 1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ) ≤ (1+2*Cflow+Cnext)*z^2 := by
    nlinarith only [flowCost,hΓ,zz,mul_le_mul_of_nonneg_left zz hFlow]
  let U := C*z^2
  let Dₐ := Real.exp ((Ca*Ecap)*z^2)
  let Dφ := Real.exp (Cder*z^2)
  have priceU : Ucost ≤ U := hCost.trans
    (mul_le_mul_of_nonneg_right (by
      unfold C
      linarith only [mul_nonneg hCa hEcap,Angle.period_pos,hCder]) (sq_nonneg _))
  have hU : 1 ≤ U := hUA.trans (hAU.trans priceU)
  have hf : 1 ≤ freq := Real.one_le_exp (Real.rpow_nonneg (sq_nonneg _) _)
  have hPeak := (amplitude ⟨0,le_rfl,hT.le⟩).1.le.trans (amplitude _).2
  have hℓ : 0 < ℓ := Real.exp_pos _
  have hℓ₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  have hAngle : Angle.period ≤ Real.exp (Angle.period*z^2) :=
    ((le_mul_of_one_le_right Angle.period_pos.le zz).trans (le_add_of_nonneg_right zero_le_one)).trans
      (Real.add_one_le_exp _)
  have amplitudePay : Angle.period*Dₐ ≤ Real.exp U := calc
    _ ≤ Real.exp (Angle.period*z^2)*Dₐ := mul_le_mul_of_nonneg_right hAngle (Real.exp_nonneg _)
    _ = Real.exp ((Angle.period+Ca*Ecap)*z^2) := by unfold Dₐ; rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp U := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by unfold C; linarith only [hEcap,hCder]) (sq_nonneg _))
  have phasePay : 1+Dφ ≤ Real.exp U := calc
    _ ≤ 2*Dφ := by linarith only [Real.one_le_exp (mul_nonneg hCder (sq_nonneg z))]
    _ ≤ Real.exp (2*z^2)*Dφ := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp (2*z^2),zz]) (Real.exp_nonneg _)
    _ = Real.exp ((2+Cder)*z^2) := by unfold Dφ; rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp U := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by unfold C; linarith only [hEcap,mul_nonneg hCa hEcap,Angle.period_pos]) (sq_nonneg _))
  have gate : ((Cs+7)*1)*U ≤ Real.log freq := by
    rw [log_second_packet_frequency_eq z₀]
    have h := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans large) (sq_nonneg z)
    unfold U
    nlinarith only [h]
  obtain ⟨_,_,hFast,_,fast,_⟩ := reserve hμ hμ₁ mach slow window center grad hu geom history early peak
  have hAamp : ContDiffOn ℝ ∞ a S := (center.literal_second_packet_amplitude hμ window hu geom).2.2.1
  have smoothPhase := (center.actual_material_phase hμ window).1
  have hOld : 0 ≤ Jold := by change 0 ≤ μ*((64*Real.exp 6+3)*Real.exp z); positivity
  have assembled := P.preparedVelocityCap_of_commonCost (P₀ := Jold+Jfast+2)
    (Ldata := 1) (Ξ := U) hN hT hf hPeak amplitude hU (hAU.trans priceU)
    (peakCost.trans (Real.exp_le_exp.mpr priceU)) (common.mono priceU le_rfl)
    (by rw [one_mul]) amplitudePay phasePay hOld hFast le_rfl gate
  refine ⟨assembled.1,?_⟩
  intro v hv agree
  apply assembled.2.2.2 v hv (by simpa only [Z,V,phaseGraph] using agree)
  · intro w hw
    have hClosed : w ∈ S := ⟨Ioo_subset_Icc_self hw.1,hw.2⟩
    have hWide : μ*w.1 ∈ Icc 0 Sslow := by
      refine ⟨mul_nonneg hμ.le hw.1.1.le,?_⟩
      rw [mul_comm]
      exact (le_div_iff₀ hμ).mp (hw.1.2.le.trans window.2.2.2.2.2.1.le)
    have read := (grad.1 ⟨μ*w.1,hWide⟩ w.2).1
    change ‖μ⁻¹ • fderiv ℝ (child.flow.v (μ*w.1/μ)) w.2‖ ≤
      (64*Real.exp 6+3)*outerShearSize z 1 at read
    rw [show μ*w.1/μ = w.1 by field_simp] at read
    have actual := mul_le_mul_of_nonneg_left read hμ.le
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hμ.le),← mul_assoc,mul_inv_cancel₀ hμ.ne',one_mul] at actual
    refine ⟨(derivatives hμ hR hNext window center same coeff w hClosed).2.1,?_⟩
    change ‖fderiv ℝ (fun y => coeff.V (w.1,y)) w.2‖ ≤ Jold
    rw [eq_spatial_slice_of_eqOn coeff.velocity_agree hClosed.1]
    exact actual
  · intro w hw
    have hClosed : w ∈ S := ⟨Ioo_subset_Icc_self hw.1,hw.2⟩
    have near : S ∈ 𝓝 w := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have damp := P.closed_leading_amplitude_derivative_le_exp_of_commonCost hT (one_le_two.trans hN)
      hℓ hℓ₁ amplitude (hUA.trans hAU) hAU peakCost common hAamp ⟨w.1,hClosed.1⟩ w.2
    have phi := (derivatives hμ hR hNext window center same coeff w hClosed).2.2.2
    have boundA : ‖fderivWithin ℝ a S w‖ ≤ Dₐ := damp.trans
      (Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCost hCa))
    have boundφ : ‖fderivWithin ℝ φ S w‖ ≤ Dφ := phi.trans
      (Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left Λ hCd.le))
    have fast' : |deriv (Angle.profile ℓ) (freq*φ w)| *‖a w‖*‖fderivWithin ℝ φ S w‖ ≤ Jfast := fast _ w hClosed
    rw [fderivWithin_of_mem_nhds near] at boundA boundφ fast'
    exact ⟨(hAamp.contDiffAt near).differentiableAt (by simp),
      (smoothPhase.contDiffAt near).differentiableAt (by simp),
      (Angle.profile_smooth hℓ hℓ₁).differentiable (by simp) _,
      boundA,boundφ,Angle.profile_abs_le hℓ hℓ₁ _,fast'⟩

end ChaplyginBlowup.Seed
