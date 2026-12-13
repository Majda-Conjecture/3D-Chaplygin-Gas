import ChaplyginBlowup.SecondPacketFiniteEnthalpyAtFrequency
import ChaplyginBlowup.SecondPacketPhysicalLeadingHessian
import ChaplyginBlowup.FirstPacketExactPhysicalCurvature

/-! The second trial's signed Hessian uses the exact parent's curvature,
the leading physical packet and the remainder of that same finite sum. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray DerivativeWeight EulerPacketMovingFrame

set_option maxRecDepth 15500 in
set_option maxHeartbeats 31000000 in
theorem eventually_positive_packet_signed_curvatures_of_parent_and_leading (η gradientCost : ℝ)
    (hη : 0 < η) (hGradCost : 0 ≤ gradientCost) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ U Rold Bflow Cnext seedTime absolute budget ζ CH absoluteParent timeBudget : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1}
      {Φ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → μ*U ≤ 1 →
      ∀ (window : FirstChildOnNextPacketWindow child U Rold Bflow Cnext),
      FirstChildSecondCenterData child U Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      (∀ (t : Icc (0:ℝ) child.nextPacketStop) x,
        ‖μ⁻¹ • fderiv ℝ (child.flow.v t) x‖ ≤ gradientCost*outerShearSize z 1) →
      ExactPhysicalPacketCurvature U absoluteParent timeBudget child.flow → timeBudget ≤ 1-4*η →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let ℓ := Real.exp (-8*z^2)
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      ∀ {hτ : 0 < μ*child.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ G G₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ G G₁ →
      let d := Real.exp (-(z^4)/32)
      (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ d*D.targetSize) →
      (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ d*D.targetSize) →
      (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let freq := outerLayerFrequency z 1
      ∃ Kparent Klead Kabs : ℝ,
        0 ≤ Kparent ∧ 0 ≤ Klead ∧ 0 ≤ Kabs ∧
        Kparent*T^2/Real.pi^2 ≤ 1-4*η ∧ Klead*T^2/Real.pi^2 ≤ η/2 ∧
        ∀ (t : I) (x : Space),
          let Hbase := fderiv ℝ (gradient (fun y : Space => (1-(coeff.C (t,y))^2)/2)) x
          let Hfast := leadingPacketEnthalpyHessian (normal (t,x)) 1
            (⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ*
              deriv (Angle.profile ℓ) (freq*φ (t,x)))
          ‖Hbase‖ ≤ absoluteParent ∧ ‖Hfast‖ ≤ Kabs ∧
          ∀ q : Space, ⟪Hbase q,q⟫_ℝ ≤ Kparent*‖q‖^2 ∧ ⟪Hfast q,q⟫_ℝ ≤ Klead*‖q‖^2 := by
  filter_upwards [eventually_positive_packet_signed_hessian_time_budget η gradientCost hη hGradCost] with z signedBudget
  intro μ U Rold Bflow Cnext seedTime absolute budget ζ CH absoluteParent timeBudget activationTime child
    Φ hμ slow window center grad physical timeBudgetLe T hT I ℓ Y m₀ normal φ
    coeff hτ hn ξ u hu D F F₁ G G₁ geom d history early peak a freq
  have Tle : T ≤ U := window.2.2.2.2.2.1.le
  have hClock : μ*T ≤ 1 := (mul_le_mul_of_nonneg_left Tle hμ.le).trans slow
  have height : D.hchild = outerShearSize z 2 := by
    obtain ⟨_,_,_,_,_,_,height,_⟩ := geom
    exact height
  let Cgrad := gradientCost*outerShearSize z 1
  let Kabs := 2*μ^2*D.hchild*Cgrad*(64*Real.exp 6+1)
  let Klead := 2*μ^2*D.hchild*Cgrad*(ℓ*(64*Real.exp 6)+d)
  have KleadPaid : Klead*T^2/Real.pi^2 ≤ η/2 := by
    unfold Klead
    rw [height]
    exact (signedBudget hμ.le hT.le hClock).2
  obtain ⟨hAbs,hLead,fastBound⟩ :=
    center.profile_particles.physical_leading_hessian_of_closed_gradient hμ window hGradCost grad hu geom history early peak
  obtain ⟨_,_,Kparent,_,_,_,_,_,_,_,_,hParent,hParentBudget,_,parent⟩ := physical
  have parentPaid : Kparent*T^2/Real.pi^2 ≤ 1-4*η :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le Tle 2) hParent)
      (sq_nonneg Real.pi)).trans (hParentBudget.trans timeBudgetLe)
  refine ⟨Kparent,Klead,Kabs,hParent,hLead,hAbs,parentPaid,KleadPaid,?_⟩
  intro t x Hbase Hfast
  have cSlice : (fun y : Space => (1-(coeff.C (t,y))^2)/2) =
      fun y => (1-((child.flow.ρ t y)⁻¹)^2)/2 :=
    funext fun y => by rw [coeff.sound_eq ⟨t.property,mem_univ y⟩]
  have parentOnSlice : ‖Hbase‖ ≤ absoluteParent ∧
      ∀ q : Space, ⟪Hbase q,q⟫_ℝ ≤ Kparent*‖q‖^2 := by
    unfold Hbase
    rw [cSlice]
    exact (parent ⟨t,Icc_subset_Icc_right Tle t.property⟩ x).2.2
  have vEq : velocityJacobian coeff.V (t,x) = velocityJacobian (Function.uncurry child.flow.v) (t,x) := by
    unfold velocityJacobian
    rw [eq_spatial_slice_of_eqOn coeff.velocity_agree t.property]
  have fastOnSlice : ‖Hfast‖ ≤ Kabs ∧ ∀ q : Space, ⟪Hfast q,q⟫_ℝ ≤ Klead*‖q‖^2 := by
    unfold Hfast
    rw [vEq]
    exact (fastBound t x (freq*φ (t,x))).2
  exact ⟨parentOnSlice.1,fastOnSlice.1,fun q => ⟨parentOnSlice.2 q,fastOnSlice.2 q⟩⟩

set_option maxRecDepth 15500 in
set_option maxHeartbeats 31000000 in
theorem eventually_second_packet_signed_curvatures_of_parent_and_leading (η : ℝ) (hη : 0 < η) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ Sslow ℓfirst K Rold Bflow Cnext seedTime absolute budget ζ CH absoluteParent timeBudget : ℝ}
      {old₀ : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
      {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst K (Function.uncurry old₀.flow.v)}
      {Φ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → Sslow ≤ 1 →
      ∀ (window : FirstChildOnNextPacketWindow child (Sslow/μ) Rold Bflow Cnext),
      FirstChildSecondCenterData child (Sslow/μ) Rold Bflow Cnext seedTime absolute budget ζ Φ →
      FirstChildSlowGradientOnWindow ray child →
      ExactPhysicalPacketCurvature (Sslow/μ) absoluteParent timeBudget child.flow → timeBudget ≤ 1-4*η →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let ℓ := Real.exp (-8*z^2)
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      ∀ {hτ : 0 < μ*child.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ G G₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ G G₁ →
      let d := Real.exp (-(z^4)/32)
      (∀ y t, t ∈ Icc 0 D.t₀ → ‖D.r y t‖*‖D.w y t‖ ≤ d*D.targetSize) →
      (∀ y t, t ∈ Icc 0 1 → D.size y t ≤ d*D.targetSize) →
      (∀ y t, t ∈ Icc 0 (D.time D.H) → ‖D.r y t‖*‖D.w y t‖ ≤ (64*Real.exp 6+1)*D.targetSize) →
      let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
      let freq := outerLayerFrequency z 1
      ∃ Kparent Klead Kabs : ℝ,
        0 ≤ Kparent ∧ 0 ≤ Klead ∧ 0 ≤ Kabs ∧
        Kparent*T^2/Real.pi^2 ≤ 1-4*η ∧ Klead*T^2/Real.pi^2 ≤ η/2 ∧
        ∀ (t : I) (x : Space),
          let Hbase := fderiv ℝ (gradient (fun y : Space => (1-(coeff.C (t,y))^2)/2)) x
          let Hfast := leadingPacketEnthalpyHessian (normal (t,x)) 1
            (⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ*
              deriv (Angle.profile ℓ) (freq*φ (t,x)))
          ‖Hbase‖ ≤ absoluteParent ∧ ‖Hfast‖ ≤ Kabs ∧
          ∀ q : Space, ⟪Hbase q,q⟫_ℝ ≤ Kparent*‖q‖^2 ∧ ⟪Hfast q,q⟫_ℝ ≤ Klead*‖q‖^2 := by
  filter_upwards [eventually_positive_packet_signed_curvatures_of_parent_and_leading η
    (64*Real.exp 6+3) hη (by positivity)] with z pay
  intro μ Sslow ℓfirst K Rold Bflow Cnext seedTime absolute budget ζ CH absoluteParent timeBudget
    old₀ child ray Φ hμ slow window center gradient physical timeBudgetLe
  have cover : μ*(Sslow/μ) ≤ 1 := by rwa [show μ*(Sslow/μ) = Sslow by field_simp]
  intro T hT I ℓ Y m₀ normal φ coeff hτ hn ξ u hu D F F₁ G G₁ geom
  exact pay hμ cover window center (gradient.on_closed_packet_slices hμ window) physical timeBudgetLe coeff hu geom

set_option maxRecDepth 15500 in
set_option maxHeartbeats 31000000 in
theorem eventually_second_packet_curvature_for_trial (N : ℕ) (hN : 2 ≤ N)
    (Cflow Cnext Ecap η : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext)
    (hEcap : 0 ≤ Ecap) (hη : 0 < η) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ CH R Ucost absoluteParent timeBudget : ℝ}
      {old₀ : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
      {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst K (Function.uncurry old₀.flow.v)}
      {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → Sslow ≤ 1 → 1 ≤ R → Bflow ≤ Cflow*(1+z^2) →
      ∀ (window : FirstChildOnNextPacketWindow child (Sslow/μ) Rold Bflow Cnext),
      FirstChildSecondCenterData child (Sslow/μ) Rold Bflow Cnext seedTime absolute budget ζ Φ →
      FirstChildSlowGradientOnWindow ray child →
      ExactPhysicalPacketCurvature (Sslow/μ) absoluteParent timeBudget child.flow → timeBudget ≤ 1-4*η →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let ℓ := Real.exp (-8*z^2)
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let X (w : SpaceTime) := Ψ w.1 w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      ∀ {hτ : 0 < μ*child.target} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hτ) m₀ hn ξ u →
      ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ G G₁ : ℝ → ℝ},
      IsSecondPacketPhysicalGeometry child Φ u D F F₁ G G₁ →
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
      P.CommonCostBound Ucost Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
      (∀ (t : I) x β, (P.oscillation 2 ((t,x),β)).snd =
        (2*⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ/
          (coeff.C (t,x)*‖normal (t,x)‖^2))*normalizedPrimitive (2*Real.pi) (Angle.profile ℓ) β) →
      let freq := outerLayerFrequency z 1
      let quarter := Real.exp (Real.log freq/4)
      let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
      let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
      ∃ Kparent Klead Kabs : ℝ, 0 ≤ Kparent ∧ 0 ≤ Klead ∧ 0 ≤ Kabs ∧
        Kparent*T^2/Real.pi^2 ≤ 1-4*η ∧ Klead*T^2/Real.pi^2 ≤ η/2 ∧
        ∀ (c : SpaceTime → ℝ), ContDiff ℝ 2 c → EqOn c (Prod.snd ∘ Z) S →
        ∀ (t : I) (x : Space),
          let H := velocityJacobian (spatialGradient (chaplyginEnthalpy (fun w => (c w)⁻¹))) (t,x)
          ‖H‖ ≤ absoluteParent+Kabs+quarter*(freq⁻¹+(freq^2)⁻¹) ∧
          ∀ q : Space, ⟪H q,q⟫_ℝ ≤
            (Kparent+Klead+quarter*(freq⁻¹+(freq^2)⁻¹))*‖q‖^2 := by
  filter_upwards [eventually_second_packet_finite_enthalpy_at_frequency N hN Cflow Cnext Ecap hFlow hNext hEcap,
    eventually_second_packet_signed_curvatures_of_parent_and_leading η hη] with z finite signed
  intro μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ CH R Ucost absoluteParent timeBudget old₀ child
    ray Φ Ψ hμ slow hR flowCost window center grad physical timeBudgetLe T hT I S ℓ Y X m₀ normal φ
    same coeff hτ hn ξ u hu D F F₁ G G₁ geom d history early peak a leading Peak old amp P common
    price peakPrice amplitude second freq quarter V Z
  obtain ⟨Kparent,Klead,Kabs,hParent,hLead,hAbs,parentPaid,leadPaid,raw⟩ :=
    signed hμ slow window center grad physical timeBudgetLe coeff hu geom history early peak
  have read := finite hμ hR flowCost window center same coeff hu geom P common price peakPrice amplitude second
  refine ⟨Kparent,Klead,Kabs,hParent,hLead,hAbs,parentPaid,leadPaid,?_⟩
  intro c hc cEq t x H
  let baseH := fderiv ℝ (gradient (fun y : Space => (1-(coeff.C (t,y))^2)/2)) x
  let fast := leadingPacketEnthalpyHessian (normal (t,x)) 1
    (⟪normal (t,x),velocityJacobian coeff.V (t,x) (a (t,x))⟫_ℝ*deriv (Angle.profile ℓ) (freq*φ (t,x)))
  let tail := quarter*(freq⁻¹+(freq^2)⁻¹)
  obtain ⟨_,_,_,_,_,err,errEq,errBound⟩ := read t x
  have H_eq := velocityJacobian_spatialGradient_enthalpy_of_slice_representative (c := Prod.snd ∘ Z)
    (t:ℝ) x (fun _ => (hc.differentiable (by norm_num)).differentiableAt)
    (fun y => cEq ⟨t.property,mem_univ y⟩)
  have decompose : H = baseH+fast+err := by
    have split : H-baseH = fast+err := by
      unfold H
      rw [H_eq]
      exact errEq
    exact (sub_eq_iff_eq_add.mp split).trans (by abel)
  obtain ⟨parentNorm,fastNorm,hSigned⟩ := raw t x
  refine ⟨?_,?_⟩
  · rw [decompose]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add parentNorm fastNorm) errBound)
  · intro q
    have errQ : ⟪err q,q⟫_ℝ ≤ tail*‖q‖^2 :=
      ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (err.le_of_opNorm_le errBound q)
        (norm_nonneg _))).trans_eq (by ring)
    rw [decompose]
    simp only [add_apply,inner_add_left]
    exact (add_le_add (add_le_add (hSigned q).1 (hSigned q).2) errQ).trans_eq (by unfold tail; ring)

end ChaplyginBlowup.Seed
