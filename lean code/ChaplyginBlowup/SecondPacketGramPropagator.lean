import ChaplyginBlowup.SecondPacketActualForwardGeometry
import ChaplyginBlowup.TransverseGeometryFromActualClosedFlow

/-! The forward propagator of the original positive-activation packet
uses its physical Gram generator and its own relative amplification. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev Variational EulerLinearDuhamel EulerPacketMovingFrame

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 16000000 in
/-- The actual geometry bounds every evolution of the physical Gram
generator on the support of the second packet. Its weight is one through
the original activation and uses the same forward geometry thereafter. -/
theorem CenteredPacketProfileParticles.second_packet_gram_propagator_family
    {μ z U R Bflow Cnext seedTime absolute budget : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space} {u : Space → ℝ → Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ)
    {D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*z^2)))}
    {F F₁ Z Z₁ : ℝ → ℝ} (data : IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁) :
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let s : I := ⟨child.target,window.1.le,window.2.1.le.trans window.2.2.2.2.1.le⟩
    let sT := s.property.1.trans s.property.2
    let X (p : SpaceTime) := Φ p.1 p.2
    let v := Function.uncurry child.flow.v
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let P := secondPacketLowCoefficientCap μ z Cnext
    ∀ (hn : m₀ ≠ 0) (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
    (∀ a (t : I), Q a t = (velocityJacobian X (t,a)).comp (fixedTransverseFrame m₀ hn).toContinuousLinearMap) →
    (∀ a (t : I), Q₁ a t = (velocityJacobian v (flowLift X (t,a))).comp (Q a t)) →
    ∃ g : Trace T ℝ,
      (∀ t : I, g t = physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t))) ∧
      (∀ t, 0 < g t) ∧ (∀ t, t ≤ s → g t = 1) ∧
      ∀ a ∈ Metric.closedBall (0:Space) (Real.exp (-8*z^2)/2),
        ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (E : Evolution T sT B),
        (∀ (t : I), B t =
          -(2:ℝ) • ((Ring.inverse (gramOperator (Q a t))).comp (Q a t).adjoint).comp (Q₁ a t)) →
        ∀ l t : I, s ≤ l → l ≤ t →
          ‖E.propagator t l‖ ≤ (P^2*(560*D.Θ^10/D.ε))*g t/g l := by
  intro T I s sT X v m₀ P hn Q Q₁ hQ hQ₁
  have hP : 0 < P := by unfold P secondPacketLowCoefficientCap; positivity [inv_pos.mpr hμ]
  have coeff := center.ray.low_label_coefficients hμ window
  obtain ⟨_,_,_,_,regular,_⟩ := center.ray
  obtain ⟨_,activation,interval,_,last,_,_,_,_,_,_,_,matrix,normal,_,_,geom⟩ := data
  have forward : D.S ⊆ Icc 0 (μ*T) := by
    rw [interval]
    exact Set.Icc_subset_Icc_left (mul_nonneg hμ.le window.1.le)
  have endClock : μ*T ≤ D.time D.H := last.ge
  let g := geometryActivationWeight geom hμ.le endClock
  let Q₀ := fixedTransverseFrame m₀ hn
  refine ⟨g,fun _ => rfl,geometryActivationWeight_pos geom hμ.le endClock,?_,?_⟩
  · intro t ht
    apply geometryActivationWeight_eq_one geom hμ.le endClock
    rw [activation]
    exact mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ child.target from ht) hμ.le
  intro a ha B E hB l t hl hlt
  have ha' : a ∈ Metric.closedBall (0:Space) (Real.exp (-8*z^2)) :=
    Metric.closedBall_subset_closedBall (half_le_self (Real.exp_nonneg _)) ha
  let y : Metric.closedBall (0:Space) (Real.exp (-8*z^2)) := ⟨a,ha'⟩
  have rate (t : I) : velocityJacobian v (flowLift X (t,a)) = μ • D.M y (μ*t) := by
    rw [matrix]
    change _ = μ • slowParticleVelocityGradient μ child.flow Φ (μ*t,a)
    rw [slowParticleVelocityGradient_eq_scaled,smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
    rw [show μ*(t:ℝ)/μ = t by field_simp [hμ.ne']]
    rfl
  have diff (t : I) :
      velocityJacobian X (t,a) = velocityJacobian (slowParticleMap μ Φ) (μ*t,a) := by
    change fderiv ℝ (fun q => Φ t q) a = fderiv ℝ (fun q => Φ (μ*(t:ℝ)/μ) q) a
    rw [show μ*(t:ℝ)/μ = t by field_simp [hμ.ne']]
  have cov (t : I) : D.r y (μ*t) = transportedPhaseCovector X m₀ (t,a) := by
    rw [normal]
    simp only [transportedPhaseCovector,inverseFlowJacobian,diff,y,m₀]
  have cap (t : I) : ‖velocityJacobian X (t,a)‖ ≤ P ∧ ‖inverseFlowJacobian X (t,a)‖ ≤ P := by
    have ht : μ*(t:ℝ) ∈ Icc 0 (μ*T) :=
      ⟨mul_nonneg hμ.le t.property.1,mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩
    have h := (coeff (μ*t) ht).1 a
    exact ⟨(congrArg norm (diff t)).trans_le h.1,by simpa only [inverseFlowJacobian,diff] using h.2.1⟩
  have bound := Ray.PhysicalGeometryConclusion.normalized_gramPropagator_bound_from_closedFlow geom y a sT hμ forward endClock s
    activation regular Q₀ hn (range_fixedTransverseFrame m₀ hn) (fun t _ => rate t)
    (fun t _ => cov t) hP cap E
  exact (bound (fun r => by rw [hB,hQ₁,hQ])).2.2 l t hl hlt

/-- The family estimate restricted to a specified physical Gram trace. -/
theorem CenteredPacketProfileParticles.second_packet_gram_propagator
    {μ z U R Bflow Cnext seedTime absolute budget : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space} {u : Space → ℝ → Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ)
    {D : PhysicalGeometryData (Metric.closedBall (0:Space) (Real.exp (-8*z^2)))}
    {F F₁ Z Z₁ : ℝ → ℝ} (data : IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁) :
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let s : I := ⟨child.target,window.1.le,window.2.1.le.trans window.2.2.2.2.1.le⟩
    let sT := s.property.1.trans s.property.2
    let X (p : SpaceTime) := Φ p.1 p.2
    let v := Function.uncurry child.flow.v
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let P := secondPacketLowCoefficientCap μ z Cnext
    ∀ (hn : m₀ ≠ 0) (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)) (A : Space → Trace T (P₂ →L[ℝ] P₂)),
    (∀ a (t : I), Q a t = (velocityJacobian X (t,a)).comp (fixedTransverseFrame m₀ hn).toContinuousLinearMap) →
    (∀ a (t : I), Q₁ a t = (velocityJacobian v (flowLift X (t,a))).comp (Q a t)) →
    (∀ a (t : I), A a t =
      -(2:ℝ) • ((Ring.inverse (gramOperator (Q a t))).comp (Q a t).adjoint).comp (Q₁ a t)) →
    ∃ g : Trace T ℝ,
      (∀ t : I, g t = physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t))) ∧
      (∀ t, 0 < g t) ∧ (∀ t, t ≤ s → g t = 1) ∧
      ∀ a ∈ Metric.closedBall (0:Space) (Real.exp (-8*z^2)/2),
        ∀ E : Evolution T sT (A a), ∀ l t : I, s ≤ l → l ≤ t →
          ‖E.propagator t l‖ ≤ (P^2*(560*D.Θ^10/D.ε))*g t/g l := by
  intro T I s sT X v m₀ P hn Q Q₁ A hQ hQ₁ hA
  obtain ⟨g,hg,pos,start,prop⟩ := center.second_packet_gram_propagator_family hμ window data hn Q Q₁ hQ hQ₁
  exact ⟨g,hg,pos,start,fun a ha E => prop a ha (A a) E (hA a)⟩

abbrev FirstChildSecondCenterData.second_packet_gram_propagator_family
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space} {u : Space → ℝ → Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ) :=
  @CenteredPacketProfileParticles.second_packet_gram_propagator_family μ z U R Bflow Cnext seedTime absolute budget child Φ u hμ window center.profile_particles

abbrev FirstChildSecondCenterData.second_packet_gram_propagator
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space} {u : Space → ℝ → Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ) :=
  @CenteredPacketProfileParticles.second_packet_gram_propagator μ z U R Bflow Cnext seedTime absolute budget child Φ u hμ window center.profile_particles

end ChaplyginBlowup.Seed
