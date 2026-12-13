import ChaplyginBlowup.SecondPacketPhysicalLeadingHessian
import ChaplyginBlowup.SecondPacketPhysicalSupport
import ChaplyginBlowup.FirstPacketLeadingRadialBudget
import ChaplyginBlowup.ExactFlowRadialCoefficients
import ChaplyginBlowup.PreparedPacketExteriorCoefficients

/-! The actual fast spatial and temporal coefficient of the second
packet is localized at the transported radius of the same parent. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray EulerPacketMovingFrame

/-- The closed-slab derivative of a material phase is controlled by its
spatial covector when the physical speed has norm at most one. -/
theorem transported_phase_derivative_norm_le
    {T : ℝ} {φ : SpaceTime → ℝ} {m v : SpaceTime → Space}
    (smooth : ContDiffOn ℝ ∞ φ (Icc 0 T ×ˢ (univ : Set Space)))
    (spatial : ∀ (t : Icc 0 T) x, HasFDerivAt (fun y => φ (t,y)) (innerSL ℝ (m (t,x))) x)
    (material : EqOn (fun w => fderivWithin ℝ φ (Icc 0 T ×ˢ (univ : Set Space)) w (1,v w)) 0
      (Icc 0 T ×ˢ (univ : Set Space)))
    {w : SpaceTime} (hw : w ∈ Icc 0 T ×ˢ (univ : Set Space)) (speed : ‖v w‖ ≤ 1) :
    ‖fderivWithin ℝ φ (Icc 0 T ×ˢ (univ : Set Space)) w‖ ≤ 2*‖m w‖ := by
  let A := fderivWithin ℝ φ (Icc 0 T ×ˢ (univ : Set Space)) w
  let D := A.comp (inr ℝ ℝ Space)
  have dNorm : ‖D‖ = ‖m w‖ := by
    unfold D A
    rw [← fderiv_spaceSlice (smooth.differentiableOn (by simp)) hw.1 w.2,
      (spatial ⟨w.1,hw.1⟩ w.2).fderiv,innerSL_apply_norm]
  have timeEq : A (1,0) = -(D (v w)) := by
    change A (1,0) = -A (0,v w)
    have sum := A.map_add (1,0) (0,v w)
    simp only [Prod.mk_add_mk,add_zero,zero_add] at sum
    linarith only [sum,show A (1,v w) = 0 from material hw]
  have timeNorm : ‖A (1,0)‖ ≤ ‖m w‖ := by
    rw [timeEq,norm_neg]
    exact (D.le_opNorm (v w)).trans (by rw [dNorm]; exact mul_le_of_le_one_right (norm_nonneg _) speed)
  apply opNorm_le_bound _ (by positivity)
  intro q
  have linear : A q = q.1 • A (1,0)+D q.2 := by
    have split : q = q.1 • ((1,0):SpaceTime)+(0,q.2) := by ext <;> simp
    conv_lhs => rw [split,map_add,map_smul]
    rfl
  rw [linear]
  calc
    _ ≤ ‖q.1 • A (1,0)‖+‖D q.2‖ := norm_add_le _ _
    _ ≤ ‖m w‖*‖q‖+‖m w‖*‖q‖ := add_le_add (by
      rw [norm_smul,mul_comm]
      exact mul_le_mul timeNorm (norm_fst_le q) (norm_nonneg _) (norm_nonneg _))
      ((D.le_opNorm q.2).trans (by rw [dNorm]; exact mul_le_mul_of_nonneg_left (norm_snd_le q) (norm_nonneg _)))
    _ = _ := by ring

set_option maxRecDepth 15500 in
set_option maxHeartbeats 32000000 in
theorem eventually_positive_packet_leading_radial_reserve
    (Cnext CH ε gradientCost : ℝ) (hNext : 0 ≤ Cnext) (hε : 0 < ε) (hGradCost : 0 ≤ gradientCost) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ U Rold Bflow seedTime absolute budget ζ : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1}
      {Φ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → μ*U ≤ 1 →
      ∀ (_window : FirstChildOnNextPacketWindow child U Rold Bflow Cnext),
      FirstChildSecondCenterData child U Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      (∀ (t : Icc (0:ℝ) child.nextPacketStop) x,
        ‖μ⁻¹ • fderiv ℝ (child.flow.v t) x‖ ≤ gradientCost*outerShearSize z 1) →
      let T := child.nextPacketStop
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let ℓ := Real.exp (-8*z^2)
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      ∀ {hτ : 0 < μ*child.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
      let d := Real.exp (-(z^4)/32)
      (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ d*D.targetSize) →
      (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ d*D.targetSize) →
      (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let K := closedFlowJacobianSup T Φ
      let r := (ℓ/2)*K
      let Pfast := 2*(64*Real.exp 6+1)*μ*outerShearSize z 2
      1 ≤ K ∧ 0 < r ∧ 0 ≤ Pfast ∧
      (∀ (t : I), tsupport (fun x => a (t,x)) ⊆ Metric.closedBall (0:Space) r) ∧
      (∀ θ w, w ∈ S → |deriv (Angle.profile ℓ) θ| * ‖a w‖*‖fderivWithin ℝ φ S w‖ ≤ Pfast) ∧
      ENNReal.ofReal (2*Pfast)*(ENNReal.ofReal (2*r)+
        (ENNReal.ofReal T)^(3/4:ℝ)*(ENNReal.ofReal (2*r))^(1/4:ℝ)) ≤ ENNReal.ofReal (ε/8) := by
  let C := 4*(64*Real.exp 6+1)
  have hC : 0 < C := by unfold C; positivity
  have limit : Tendsto (fun z : ℝ => 2*Real.exp (-(1/4:ℝ)*z^2)) atTop (𝓝 0) := by
    simpa only [Real.rpow_ofNat,Real.rpow_zero,one_mul,mul_zero] using
      (stretched_exponential_dominates_power (by norm_num : (0:ℝ) < 2)
        (by norm_num : (0:ℝ) < 1/4) (0:ℝ)).const_mul (2:ℝ)
  filter_upwards [eventually_ge_atTop (max 1 (2*Real.log C)),
    limit.eventually_lt_const (show 0 < ε/8 from div_pos hε (by norm_num)),
    eventually_second_packet_physical_support Cnext CH hNext] with z hz hSmall support
  intro μ U Rold Bflow seedTime absolute budget ζ activationTime child Φ hμ hμ₁ mach slow
    window center grad T I S ℓ Y m₀ φ hτ hn ξ u hu D F F₁ Z Z₁ geom d history early peak a K r Pfast
  have hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have clock : μ*T ≤ 1 := (mul_le_mul_of_nonneg_left window.2.2.2.2.2.1.le hμ.le).trans slow
  have hz₁ : 1 ≤ z := (le_max_left _ _).trans hz
  have zz : z ≤ z^2 := by simpa only [pow_one] using pow_le_pow_right₀ hz₁ (by decide : 1 ≤ 2)
  have hzlog : 2*Real.log C ≤ z^2 := ((le_max_right _ _).trans hz).trans zz
  have scale : C ≤ Real.exp (z^2/2) := by
    rw [← Real.exp_log hC]
    exact Real.exp_le_exp.mpr (by linarith only [hzlog])
  have height : D.hchild = outerShearSize z 2 := by
    obtain ⟨_,_,_,_,_,_,h,_⟩ := geom
    exact h
  have hFast : 0 ≤ Pfast := by
    change 0 ≤ 2*(64*Real.exp 6+1)*μ*Real.exp (z^2)
    positivity
  obtain ⟨hK,Kexp,rPos,ball,_,_,_⟩ := support hμ mach window center
  have diameter : 2*r ≤ Real.exp (-7*z^2) := calc
    _ = ℓ*K := by unfold r; ring
    _ ≤ ℓ*Real.exp (z^2) := mul_le_mul_of_nonneg_left Kexp (Real.exp_nonneg _)
    _ = _ := by unfold ℓ; rw [← Real.exp_add]; congr 1; ring
  have ampPrice : 2*Pfast ≤ μ*Real.exp ((3/2:ℝ)*z^2) := calc
    _ = μ*(C*Real.exp (z^2)) := by
      unfold Pfast C
      rw [show outerShearSize z 2 = Real.exp (z^2) from rfl]
      ring
    _ ≤ μ*(Real.exp (z^2/2)*Real.exp (z^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right scale (Real.exp_nonneg _)) hμ.le
    _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have moment := first_packet_leading_radial_budget (sq_nonneg z) hμ hμ₁ hT.le clock
    (mul_nonneg zero_le_two rPos.le) (mul_nonneg zero_le_two hFast)
    diameter ampPrice
  obtain ⟨_,_,fast⟩ := center.profile_particles.physical_leading_hessian_of_closed_gradient hμ window hGradCost grad hu geom history early peak
  obtain ⟨_,_,_,_,_,_,_,_,_,initialSupport⟩ := center.profile_particles.literal_second_packet_amplitude hμ window hu geom
  obtain ⟨hφ,_,transport,_,spatial⟩ := center.profile_particles.actual_material_phase hμ window
  refine ⟨hK,rPos,hFast,?_,?_,moment.trans (ENNReal.ofReal_le_ofReal hSmall.le)⟩
  · intro t x hx
    obtain ⟨y,hy,rfl⟩ := initialSupport t t.property hx
    exact ball t t.property hy
  · rintro θ ⟨t,x⟩ ht
    let m (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    have speed : ‖child.flow.v t x‖ ≤ 1 := by
      have state := center.2.2.2.2.1 (t,x) ht
      linarith only [state.2.1,state.2.2]
    have hD := transported_phase_derivative_norm_le (m := m) hφ
      (fun s y => (spatial s y).2.2.1) transport ht speed
    have relative := (fast ⟨t,ht.1⟩ x θ).1
    have bound := mul_le_mul_of_nonneg_left hD
      (mul_nonneg (abs_nonneg (deriv (Angle.profile ℓ) θ)) (norm_nonneg (a (t,x))))
    change ‖fderivWithin ℝ φ S (t,x)‖ ≤ 2*‖m (t,x)‖ at hD
    calc
      _ ≤ (|deriv (Angle.profile ℓ) θ| * ‖a (t,x)‖)*(2*‖m (t,x)‖) := bound
      _ = 2*(|deriv (Angle.profile ℓ) θ| * ‖a (t,x)‖*‖m (t,x)‖) := by ring
      _ ≤ Pfast := by
        unfold Pfast
        rw [← height]
        exact (mul_le_mul_of_nonneg_left relative zero_le_two).trans_eq (by ring)

set_option maxRecDepth 15500 in
set_option maxHeartbeats 32000000 in
theorem eventually_second_packet_leading_radial_reserve
    (Cnext CH ε : ℝ) (hNext : 0 ≤ Cnext) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ : ℝ}
      {old₀ : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
      {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst K (Function.uncurry old₀.flow.v)}
      {Φ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → Sslow ≤ 1 →
      ∀ (_window : FirstChildOnNextPacketWindow child (Sslow/μ) Rold Bflow Cnext),
      FirstChildSecondCenterData child (Sslow/μ) Rold Bflow Cnext seedTime absolute budget ζ Φ →
      FirstChildSlowGradientOnWindow ray child →
      let T := child.nextPacketStop
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let ℓ := Real.exp (-8*z^2)
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      ∀ {hτ : 0 < μ*child.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
      let d := Real.exp (-(z^4)/32)
      (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ d*D.targetSize) →
      (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ d*D.targetSize) →
      (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let K := closedFlowJacobianSup T Φ
      let r := (ℓ/2)*K
      let Pfast := 2*(64*Real.exp 6+1)*μ*outerShearSize z 2
      1 ≤ K ∧ 0 < r ∧ 0 ≤ Pfast ∧
      (∀ (t : I), tsupport (fun x => a (t,x)) ⊆ Metric.closedBall (0:Space) r) ∧
      (∀ θ w, w ∈ S → |deriv (Angle.profile ℓ) θ| * ‖a w‖*‖fderivWithin ℝ φ S w‖ ≤ Pfast) ∧
      ENNReal.ofReal (2*Pfast)*(ENNReal.ofReal (2*r)+
        (ENNReal.ofReal T)^(3/4:ℝ)*(ENNReal.ofReal (2*r))^(1/4:ℝ)) ≤ ENNReal.ofReal (ε/8) := by
  filter_upwards [eventually_positive_packet_leading_radial_reserve Cnext CH ε (64*Real.exp 6+3)
    hNext hε (by positivity)] with z prepare
  intro μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ old₀ child ray Φ hμ hμ₁ mach slow
    window center gradient
  have cover : μ*(Sslow/μ) ≤ 1 := by rwa [show μ*(Sslow/μ) = Sslow by field_simp]
  intro T I S ℓ Y m₀ φ hτ hn ξ u hu D F F₁ Z Z₁ geom
  exact prepare hμ hμ₁ mach cover window center (gradient.on_closed_packet_slices hμ window) hu geom

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
/-- Read the six first-order radial coefficients of the actual first child
through the same representative used for the second finite sum. -/
theorem FirstChildSecondCenterData.second_packet_parent_newton_radial
    {μ z U Rold Bflow Cnext seedTime absolute budget ζ δ ε : ℝ}
    {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (window : FirstChildOnNextPacketWindow child U Rold Bflow Cnext)
    (center : FirstChildSecondCenterData child U Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime)
    (radial : SeedSpatialRadialEnvelope child.nextPacketStop (ENNReal.ofReal δ) child.flow)
    (paid : 7*δ ≤ ε/2) :
    let T := child.nextPacketStop
    let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
      (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
    ∃ B : ℝ → ℝ, Measurable B ∧ AntitoneOn B (Ioi 0) ∧ (∀ r, 0 ≤ B r) ∧
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients coeff.C coeff.V (t,x) i ≤ B ‖x‖) ∧
      eLpNorm B 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 ν ≤ ENNReal.ofReal (ε/2) := by
  intro T hT ν coeff
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  have parentRange (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      ‖child.flow.v t x‖ ≤ 1 ∧ (child.flow.ρ t x)⁻¹ ≤ 2 := by
    have state := center.2.2.2.2.1 (t,x) ⟨Ioo_subset_Icc_self ht,mem_univ x⟩
    exact ⟨by linarith only [state.2.1,state.2.2],by linarith only [state.2.1]⟩
  obtain ⟨B,meas,anti,nonneg,_,cost,controls⟩ :=
    SeedSpatialRadialEnvelope.exact_firstOrder_coefficients window.2.2.2.2.2.2.1
      (by norm_num : (0:ℝ) ≤ 2) parentRange radial
  have price : eLpNorm B 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 ν ≤ ENNReal.ofReal (7*δ) := by
    simpa only [show max (2:ℝ) (3*2+1) = 7 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7)] using cost
  refine ⟨B,meas,anti,nonneg,?_,price.trans (ENNReal.ofReal_le_ofReal paid)⟩
  intro t ht x i
  have near : S ∈ 𝓝 ((t,x) : SpaceTime) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  rw [newtonFirstOrderCoefficients_eq_of_eventuallyEq
    (Filter.mem_of_superset near (fun _ hw => coeff.sound_eq hw))
    (Filter.mem_of_superset near (fun _ hw => coeff.velocity_agree hw))]
  exact (controls t ht x).2 i

end ChaplyginBlowup.Seed
