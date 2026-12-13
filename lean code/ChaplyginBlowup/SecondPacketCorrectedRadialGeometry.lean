import ChaplyginBlowup.SecondPacketTrialParentDerivatives
import ChaplyginBlowup.SecondPacketTrialParentMaps
import ChaplyginBlowup.SoundProfileLeadingAmplitudeDerivative

/-! Read the radial comparison data for the second packet from its actual
transported leading wave and the inverse map of the certified first parent. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray EulerPacketMovingFrame

set_option maxRecDepth 15000 in
set_option maxHeartbeats 24000000 in
theorem exists_positive_packet_radial_geometry_cost
    (N : ℕ) (hN : 1 ≤ N) (Cflow Cnext CH Ecap : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext)
    (hEcap : 0 ≤ Ecap) (gradientCost : ℝ) (hGradCost : 0 ≤ gradientCost) :
    ∃ Egeom : ℝ, 0 ≤ Egeom ∧ ∀ᶠ z : ℝ in atTop,
      ∀ {μ Uparent Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad : ℝ}
        {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1}
      {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → μ*Uparent ≤ 1 →
      1 ≤ Rmean → Bflow ≤ Cflow*(1+z^2) →
      ∀ (window : FirstChildOnNextPacketWindow child Uparent Rold Bflow Cnext),
      FirstChildSecondCenterData child Uparent Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      (∀ (t : Icc (0:ℝ) child.nextPacketStop) x,
        ‖μ⁻¹ • fderiv ℝ (child.flow.v t) x‖ ≤ gradientCost*outerShearSize z 1) →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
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
      let d₀ := Real.exp (-(z^4)/32)
      (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      ∀ {amp : I → ℝ} (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
        (Metric.closedBall 0 (ℓ/2)) (fun w => (coeff.V w,coeff.C w)) φ amp
        (fun w => (Angle.profile ℓ w.2 • a w.1,0))),
      1 ≤ Ucost → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → P.CommonCostBound Ucost Ugrad →
      let L := closedFlowJacobianSup T Φ
      let freq := outerLayerFrequency z 1
      let Afast := 2*(64*Real.exp 6+1)*μ*Real.exp (z^2)
      1 ≤ L ∧ 0 < (ℓ/2)*L ∧ 2*((ℓ/2)*L) ≤ Real.exp (-7*z^2) ∧
      (∀ (t : I) x, X (t,Y (t,x)) = x) ∧
      (∀ (t : I) y, ‖X (t,y)‖ ≤ L*‖y‖) ∧
      ∃ Djet : ℝ, Angle.period*Djet ∈ Icc 0 (Real.exp (Egeom*z^2)) ∧
        Djet ∈ Icc 0 (Real.exp (Egeom*z^2)) ∧
        ∀ t ∈ Ioo (0:ℝ) T, ∀ x,
          let w : SpaceTime := (t,x)
          DifferentiableAt ℝ a w ∧ DifferentiableAt ℝ φ w ∧
            DifferentiableAt ℝ (Angle.profile ℓ) (freq*φ w) ∧
            ‖fderiv ℝ a w‖ ≤ Djet ∧ ‖fderiv ℝ φ w‖ ≤ Djet ∧
            |Angle.profile ℓ (freq*φ w)| ≤ Angle.period ∧
            |deriv (Angle.profile ℓ) (freq*φ w)| * ‖a w‖ * ‖fderiv ℝ φ w‖ ≤ Afast := by
  obtain ⟨Cd,hCd,derivatives⟩ := exists_second_packet_trial_parent_derivative_cost
  let Cs := 65549+‖soundFibreEquiv.symm.toContinuousLinearMap‖
  let Cbase := 1+2*Cflow+Cnext
  let Cder := Cs*Ecap+Cd*Cbase
  let F := max 1 Angle.period
  let Egeom := Cder+Real.log F
  have hCs : 0 ≤ Cs := by unfold Cs; positivity
  have hB : 0 ≤ Cbase := by unfold Cbase; linarith only [hFlow,hNext]
  have hd : 0 ≤ Cder := add_nonneg (mul_nonneg hCs hEcap) (mul_nonneg hCd.le hB)
  have fOne : 1 ≤ F := le_max_left _ _
  have hlog := Real.log_nonneg fOne
  refine ⟨Egeom,add_nonneg hd hlog,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_second_packet_physical_support Cnext CH hNext,
    eventually_positive_packet_leading_radial_reserve Cnext CH 1 gradientCost hNext zero_lt_one hGradCost] with z hz support radial
  intro μ Uparent Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad activationTime child Φ Ψ
    hμ hμ₁ mach slow hRm flowCost window center grad T hT I ℓ X Y m₀ normal φ same coeff hτ hn ξ u hu
    D f f₁ Z Z₁ geom d₀ oldSize earlySize peakSize a Peak amp P hu₁ hUA ucap peakPay hAmp common L freq Afast
  let S := I ×ˢ (univ : Set Space)
  have hz₀ := zero_le_one.trans hz
  have zz : 1 ≤ z^2 := one_le_pow₀ hz
  have Γcap : Cnext*(outerFastScale z 2)^(7/16:ℝ) ≤ Cnext*z^2 := by
    have powered : (outerFastScale z 2)^(7/16:ℝ) = z^(7/4:ℝ) := by
      change ((z^2)^2)^(7/16:ℝ) = _
      rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul hz₀]
      norm_num
    rw [powered]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (7:ℝ)/4 ≤ 2)) hNext
  have Λcap : 1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ) ≤ Cbase*z^2 := by
    unfold Cbase
    nlinarith only [flowCost,Γcap,zz,mul_le_mul_of_nonneg_left zz hFlow]
  obtain ⟨L₁,Lcap,hRadius,_,_,_,_⟩ := support hμ mach window center
  have diameter : 2*((ℓ/2)*L) ≤ Real.exp (-7*z^2) := calc
    _ = ℓ*L := by ring
    _ ≤ ℓ*Real.exp (z^2) := mul_le_mul_of_nonneg_left Lcap (Real.exp_nonneg _)
    _ = _ := by unfold ℓ; rw [← Real.exp_add]; congr 1; ring
  have hℓ : 0 < ℓ := Real.exp_pos _
  have hℓ₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  have ⟨_,_,smoothA,smoothφ,_,_,_,_,_,_⟩ := center.profile_particles.literal_second_packet_amplitude hμ window hu geom
  obtain ⟨_,_,_,_,fast,_⟩ := radial hμ hμ₁ mach slow window center grad hu geom oldSize earlySize peakSize
  let Djet := Real.exp (Cder*z^2)
  have hPrice : Djet ≤ Real.exp (Egeom*z^2) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hlog) (sq_nonneg z))
  have fPrice : Angle.period*Djet ≤ Real.exp (Egeom*z^2) := calc
    _ ≤ F*Djet := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    _ = Real.exp (Real.log F+Cder*z^2) := by rw [Real.exp_add,Real.exp_log (zero_lt_one.trans_le fOne)]
    _ ≤ _ := by
      unfold Egeom
      rw [Real.exp_le_exp,add_mul]
      linarith only [le_mul_of_one_le_right hlog zz]
  refine ⟨L₁,hRadius,diameter,?_,?_,Djet,
    ⟨mul_nonneg Angle.period_pos.le (Real.exp_nonneg _),fPrice⟩,⟨Real.exp_nonneg _,hPrice⟩,?_⟩
  · intro t x
    change Ψ t ((Φ t).symm x) = x
    rw [same t.property]
    exact (Φ t).apply_symm_apply x
  · intro t y
    simpa only [X,same t.property,L] using center.norm_next_particle_le_closed_sup t y
  · intro t ht x w
    have ws : w ∈ S := ⟨Ioo_subset_Icc_self ht,mem_univ _⟩
    have interior : w ∈ Ioo 0 T ×ˢ (univ : Set Space) := ⟨ht,mem_univ _⟩
    have near : S ∈ 𝓝 w := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds interior) (fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩)
    have ad := ((smoothA.contDiffAt near).differentiableAt (by simp))
    have pd := ((smoothφ.contDiffAt near).differentiableAt (by simp))
    have aRead := P.closed_leading_amplitude_derivative_le_exp_of_commonCost hT hN hℓ hℓ₁
      hAmp hu₁ hUA peakPay common smoothA ⟨t,ws.1⟩ x
    have pRead := (derivatives hμ hRm hNext window center same coeff w ws).2.2.2
    have fastRead := fast (freq*φ w) w ws
    rw [fderivWithin_of_mem_nhds near] at aRead pRead fastRead
    refine ⟨ad,pd,(Angle.profile_hasDerivAt hℓ hℓ₁ _).differentiableAt,
      aRead.trans (Real.exp_le_exp.mpr ?_),pRead.trans (Real.exp_le_exp.mpr ?_),
      Angle.profile_abs_le hℓ hℓ₁ _,fastRead⟩
    · change Cs*Ucost ≤ Cder*z^2
      calc
        _ ≤ Cs*(Ecap*z^2) := mul_le_mul_of_nonneg_left ucap hCs
        _ = (Cs*Ecap)*z^2 := (mul_assoc _ _ _).symm
        _ ≤ (Cs*Ecap)*z^2+(Cd*Cbase)*z^2 :=
          le_add_of_nonneg_right (mul_nonneg (mul_nonneg hCd.le hB) (sq_nonneg z))
        _ = _ := by unfold Cder; ring
    · calc
        _ ≤ Cd*(Cbase*z^2) := mul_le_mul_of_nonneg_left Λcap hCd.le
        _ = (Cd*Cbase)*z^2 := (mul_assoc _ _ _).symm
        _ ≤ (Cs*Ecap)*z^2+(Cd*Cbase)*z^2 :=
          le_add_of_nonneg_left (mul_nonneg (mul_nonneg hCs hEcap) (sq_nonneg z))
        _ = _ := by unfold Cder; ring

set_option maxRecDepth 15000 in
set_option maxHeartbeats 24000000 in
theorem exists_second_packet_radial_geometry_cost
    (N : ℕ) (hN : 1 ≤ N) (Cflow Cnext CH Ecap : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext)
    (hEcap : 0 ≤ Ecap) :
    ∃ Egeom : ℝ, 0 ≤ Egeom ∧ ∀ᶠ z : ℝ in atTop,
      ∀ {μ Sslow ℓfirst J Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad : ℝ}
        {old₀ : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
        {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst J (Function.uncurry old₀.flow.v)}
        {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → Sslow ≤ 1 →
      1 ≤ Rmean → Bflow ≤ Cflow*(1+z^2) →
      ∀ (window : FirstChildOnNextPacketWindow child (Sslow/μ) Rold Bflow Cnext),
      FirstChildSecondCenterData child (Sslow/μ) Rold Bflow Cnext seedTime absolute budget ζ Φ →
      FirstChildSlowGradientOnWindow ray child →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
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
      let d₀ := Real.exp (-(z^4)/32)
      (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ d₀*D.targetSize) →
      (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
      ∀ {amp : I → ℝ} (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal
        (Metric.closedBall 0 (ℓ/2)) (fun w => (coeff.V w,coeff.C w)) φ amp
        (fun w => (Angle.profile ℓ w.2 • a w.1,0))),
      1 ≤ Ucost → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → P.CommonCostBound Ucost Ugrad →
      let L := closedFlowJacobianSup T Φ
      let freq := outerLayerFrequency z 1
      let Afast := 2*(64*Real.exp 6+1)*μ*Real.exp (z^2)
      1 ≤ L ∧ 0 < (ℓ/2)*L ∧ 2*((ℓ/2)*L) ≤ Real.exp (-7*z^2) ∧
      (∀ (t : I) x, X (t,Y (t,x)) = x) ∧
      (∀ (t : I) y, ‖X (t,y)‖ ≤ L*‖y‖) ∧
      ∃ Djet : ℝ, Angle.period*Djet ∈ Icc 0 (Real.exp (Egeom*z^2)) ∧
        Djet ∈ Icc 0 (Real.exp (Egeom*z^2)) ∧
        ∀ t ∈ Ioo (0:ℝ) T, ∀ x,
          let w : SpaceTime := (t,x)
          DifferentiableAt ℝ a w ∧ DifferentiableAt ℝ φ w ∧
            DifferentiableAt ℝ (Angle.profile ℓ) (freq*φ w) ∧
            ‖fderiv ℝ a w‖ ≤ Djet ∧ ‖fderiv ℝ φ w‖ ≤ Djet ∧
            |Angle.profile ℓ (freq*φ w)| ≤ Angle.period ∧
            |deriv (Angle.profile ℓ) (freq*φ w)| * ‖a w‖ * ‖fderiv ℝ φ w‖ ≤ Afast := by
  obtain ⟨E,hE,build⟩ := exists_positive_packet_radial_geometry_cost N hN Cflow Cnext CH Ecap hFlow hNext hEcap
    (64*Real.exp 6+3) (by positivity)
  refine ⟨E,hE,?_⟩
  filter_upwards [build] with z read
  intro μ Sslow ℓfirst J Rold Bflow seedTime absolute budget ζ Rmean Ucost Ugrad old₀ child ray Φ Ψ
    hμ hμ₁ mach slow hRm flowCost window center grad T hT I ℓ X Y m₀ normal φ same coeff hτ hn ξ u hu
    D f f₁ Z Z₁ geom d₀ past early peak a Peak amp P
  have cover : μ*(Sslow/μ) ≤ 1 := by rwa [show μ*(Sslow/μ) = Sslow by field_simp]
  exact read hμ hμ₁ mach cover hRm flowCost window center (grad.on_closed_packet_slices hμ window)
    same coeff hu geom past early peak P

end ChaplyginBlowup.Seed
