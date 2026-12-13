import ChaplyginBlowup.SecondPacketLeadingClosedSpatial
import ChaplyginBlowup.SecondPacketClosedInverseLowCaps
import ChaplyginBlowup.ClosedParentLagrangianCoefficientAgreement
import ChaplyginBlowup.SecondPacketLiteralReflection
import ChaplyginBlowup.OuterSeedFirstPacketNormalization

/-! The literal second wave keeps its activation, phase and support
when it is used with the inverse's closed representatives. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev Variational EulerLinearDuhamel EulerPacketMovingFrame
local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option maxRecDepth 15500 in
set_option maxHeartbeats 32000000 in
theorem FirstChildSecondCenterData.literal_geometry_for_closed_prefix
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ Ψ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime)
    (clock : μ*child.target ≤ seedTime) (small : budget ≤ 1) :
    let T := child.nextPacketStop
    let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let s : I := ⟨child.target,window.1.le,window.2.1.le.trans window.2.2.2.2.1.le⟩
    let ℓ := Real.exp (-8*z^2)
    let L := μ*child.target
    let P := secondPacketLowCoefficientCap μ z Cnext
    let X (w : SpaceTime) := Ψ w.1 w.2
    let Y₀ (w : SpaceTime) := (Φ w.1).symm w.2
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let φ (w : SpaceTime) := innerSL ℝ m₀ (Y₀ w)
    let b (w : SpaceTime) := (velocityJacobian Y₀ w).adjoint m₀
    let c (w : SpaceTime) := (child.flow.ρ w.1 w.2)⁻¹
    let v := Function.uncurry child.flow.v
    EqOn Ψ Φ I →
    ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2) c v),
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : P₂} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
    ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y₀ w)) •
      u (Y₀ w) (μ*w.1)
    let grad (w : SpaceTime) := gradient (fun x => chaplyginEnthalpy (fun q => (coeff.C q)⁻¹) (w.1,x)) w.2
    let J := P^2*(560*D.Θ^10/D.ε)
    let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
    ∀ g : Trace T ℝ, (∀ t : I, g t = physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t))) →
    0 < D.amplitude ∧ ‖m₀‖ = 1 ∧ 0 ≤ J ∧ 0 ≤ Peak ∧ (∀ t, D.amplitude*g t ≤ Peak) ∧
    ContDiffOn ℝ ∞ b S ∧ ContDiffOn ℝ ∞ φ S ∧ ContDiffOn ℝ ∞ a S ∧
    (∀ w ∈ S, b w ≠ 0 ∧ ⟪b w,a w⟫_ℝ = 0) ∧
    (∀ y (t : I), b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) ∧
    EqOn b (spatialGradient φ) Si ∧ EqOn (materialDerivative coeff.V φ) 0 Si ∧
    (∀ w ∈ Si, materialDerivative coeff.V a w = amplitudeRhs
      (velocityJacobian coeff.V w) (b w) (a w)) ∧
    (∀ (t : I) y, y ∉ Metric.closedBall (0:Space) (ℓ/2) → a (t,X (t,y)) = 0) ∧
    (∀ t ∈ Ioo (0:ℝ) (s:ℝ), ∀ x, momentumResidual (fun q => (coeff.C q)⁻¹) coeff.V (t,x) = 0) ∧
    (∀ y (t : I), ‖velocityJacobian coeff.V (flowLift X (t,y))‖ ≤ μ*P) ∧
    (∀ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
      (∀ y (t : I), Q y t = (velocityJacobian X (t,y)).comp (fixedTransverseFrame m₀ hn).toContinuousLinearMap) →
      (∀ y (t : I), Q₁ y t = (velocityJacobian coeff.V (flowLift X (t,y))).comp (Q y t)) →
      ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (E : Evolution T hT.le B),
        (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
        ∀ l t : I, s ≤ l → l ≤ t → ‖E.propagator t l‖ ≤ J*g t/g l) ∧
    ∃ Kh : ℝ, 0 ≤ Kh ∧ Kh*(s:ℝ)^2 ≤ 1 ∧ 0 < 1-Kh*((s:ℝ)/Real.pi)^2 ∧
      ∀ y (t : I), t ≤ s → ∀ e : Space,
        ⟪velocityJacobian grad (flowLift X (t,y)) e,e⟫_ℝ ≤ Kh*‖e‖^2 := by
  intro T hT I S Si s ℓ L P X Y₀ m₀ φ b c v same coeff hL hn ξ u hu D F F₁ Z Z₁ data a grad J Peak g gValue
  let X₀ (w : SpaceTime) := Φ w.1 w.2
  have sLe : (s:ℝ) ≤ T := s.property.2
  obtain ⟨_,_,_,_,regular,xSmooth,ySmooth,_,_,_,_,_,_,_,_,normM,_,_⟩ := center.1
  have rayData := data
  obtain ⟨_,_,_,_,endTime,_,_,_,_,_,_,_,_,_,_,_,geometry⟩ := rayData
  have endClock : μ*T ≤ D.time D.H := endTime.ge
  have peakCap (t : I) : D.amplitude*g t ≤ Peak := by
    rw [gValue t]
    exact geometryActivationWeight_amplitude_le geometry hμ.le endClock t
  obtain ⟨hα,_,aSmooth,φSmooth,bSmooth,φWithin,bOrth,amplitude,_,support⟩ :=
    center.profile_particles.literal_second_packet_amplitude hμ window hu data
  obtain ⟨_,_,_,phaseD,phasePull,_,_⟩ := regular.material_phase_on_closed_slab Φ hT xSmooth ySmooth m₀
  have xEq (t : I) (x : Space) : X (t,x) = X₀ (t,x) := congrArg (fun f : Space ≃ₜ Space => f x) (same t.property)
  have jacX (t : I) (x : Space) : velocityJacobian X (t,x) = velocityJacobian X₀ (t,x) := by
    unfold velocityJacobian
    rw [funext (xEq t)]
  have jacV (t : I) (x : Space) : velocityJacobian coeff.V (t,x) = velocityJacobian v (t,x) := by
    rw [velocityJacobian,velocityJacobian,eq_spatial_slice_of_eqOn coeff.velocity_agree t.property]
  have inside : Si ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have openSi : IsOpen Si := isOpen_Ioo.prod isOpen_univ
  have near {w : SpaceTime} (hw : w ∈ Si) : S ∈ 𝓝 w :=
    Filter.mem_of_superset (openSi.mem_nhds hw) inside
  have jacCap := center.inverse_velocity_jacobian_bound hμ window coeff.V coeff.velocity_agree
  refine ⟨hα,normM,by unfold J; positivity [D.Theta_pos,D.epsilon_pos],by
    unfold Peak; positivity [D.delta_nonneg,D.child_nonneg,D.ray_scale_pos],peakCap,
    bSmooth,φSmooth,aSmooth,bOrth,?_,?_,?_,?_,?_,?_,fun y t => jacCap t (X (t,y)),?_,?_⟩
  · intro y t
    calc
      b (t,X (t,y)) = b (t,X₀ (t,y)) := congrArg (fun x => b (t,x)) (xEq t y)
      _ = transportedPhaseCovector X₀ m₀ (t,y) := phasePull t y
      _ = transportedPhaseCovector X m₀ (t,y) := by
        simp only [transportedPhaseCovector,inverseFlowJacobian,jacX t y]
  · rintro ⟨t,x⟩ hw
    have diff := (φSmooth.differentiableOn (by simp) (t,x) (inside hw)).differentiableAt (near hw)
    rw [spatialGradient_slice diff,gradient,(phaseD ⟨t,Ioo_subset_Icc_self hw.1⟩ x).fderiv]
    exact ((InnerProductSpace.toDual ℝ Space).symm_apply_apply _).symm
  · intro w hw
    change materialDerivative coeff.V φ w = 0
    have h := φWithin (inside hw)
    change fderivWithin ℝ φ S w (1,v w) = 0 at h
    rw [fderivWithin_of_mem_nhds (near hw)] at h
    simpa only [materialDerivative,coeff.velocity_agree (inside hw)] using h
  · exact leadingAmplitude_material_equation_of_closed_velocity_agreement coeff.velocity_agree amplitude
  · intro t y hy
    rw [xEq t y]
    by_contra h
    obtain ⟨y',hy',he⟩ := support t t.property (subset_tsupport _ h)
    have he' : y' = y := (Φ t).injective he
    exact hy (he' ▸ hy')
  · intro t ht x
    have hw : (t,x) ∈ Si := ⟨⟨ht.1,ht.2.trans_le sLe⟩,mem_univ _⟩
    have vNear : coeff.V =ᶠ[𝓝 (t,x)] v :=
      Filter.mem_of_superset (near hw) fun _ hp => coeff.velocity_agree hp
    have eNear : chaplyginEnthalpy (fun q => (coeff.C q)⁻¹) =ᶠ[𝓝 (t,x)]
        chaplyginEnthalpy (Function.uncurry child.flow.ρ) :=
      Filter.mem_of_superset (near hw) fun w hp => by
        change (1-((coeff.C w)⁻¹)⁻¹^2)/2 = (1-((child.flow.ρ w.1 w.2)⁻¹)^2)/2
        rw [inv_inv,coeff.sound_eq hp]
    rw [momentumResidual,materialDerivative,vNear.fderiv_eq,coeff.velocity_agree (inside hw),spatialGradient,eNear.fderiv_eq]
    exact window.2.2.2.2.2.2.1.momentum_residual_zero hw.1 x
  · intro Q Q₁ q q₁
    have q₀ (y : Space) (t : I) :
        Q y t = (velocityJacobian X₀ (t,y)).comp (fixedTransverseFrame m₀ hn).toContinuousLinearMap := by
      rw [q,jacX]
    have q₁₀ (y : Space) (t : I) :
        Q₁ y t = (velocityJacobian v (flowLift X₀ (t,y))).comp (Q y t) := by
      rw [q₁,flowLift,flowLift,xEq,jacV]
    obtain ⟨g₀,g₀Value,_,_,prop⟩ := center.profile_particles.second_packet_gram_propagator_family hμ window data hn Q Q₁ q₀ q₁₀
    have e : g₀ = g := by ext t; exact (g₀Value t).trans (gValue t).symm
    rw [← e]
    exact prop
  · let Q₀ := (fixedTransverseFrame m₀ hn).toContinuousLinearMap
    obtain ⟨Q,Q₁,_,_,_,_,_,_,frame⟩ := center.profile_particles.physical_transverse_trace hμ window hu
    obtain ⟨Kh,hKh,hTime,gap,H,_,hH,cap,_⟩ := center.profile_particles.physical_history_curvature hμ window clock small Q₀ Q Q₁
      (fun y t => (frame y t).1) (fun y t => by rw [(frame y t).2.2.1,(frame y t).2.1])
    refine ⟨Kh,hKh,hTime,gap,?_⟩
    intro y t ht e
    have eg : (fun x => grad (t,x)) = fun x => gradient (fun w : Space => (1-c (t,w)^2)/2) x := by
      funext x
      simp only [grad,chaplyginEnthalpy,inv_inv]
      congr 2
      exact funext fun w => congrArg (fun d : ℝ => (1-d^2)/2)
        (coeff.sound_eq (show ((t:ℝ),w) ∈ S from ⟨t.property,mem_univ _⟩))
    have hh := (cap y t ht).2.2 e
    rw [hH] at hh
    simpa only [flowLift,velocityJacobian,eg,xEq] using hh

end ChaplyginBlowup.Seed
