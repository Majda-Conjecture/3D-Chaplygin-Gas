import ChaplyginBlowup.SecondPacketLeadingClosedSpatial
import ChaplyginBlowup.SecondPacketPhysicalSupport
import ChaplyginBlowup.SecondPacketPaymentAtActualScale

/-! The actual second leading packet pays the logarithmic cost on its
original support scale, as required before the finite profile recurrence. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev DerivativeWeight EulerPacketMovingFrame

private theorem log_one_add_le_of_le_exp {v x : ℝ}
    (hv : 0 ≤ v) (hx : 0 ≤ x) (cap : v ≤ Real.exp x) : Real.log (1+v) ≤ 1+x := by
  have h := Real.log_le_log (show 0 < 1+v by positivity)
    (show 1+v ≤ 2*Real.exp x by linarith only [cap,Real.one_le_exp hx])
  rw [Real.log_mul (by norm_num) (Real.exp_pos x).ne',Real.log_exp] at h
  linarith only [h,Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

set_option maxRecDepth 9500 in
set_option maxHeartbeats 10500000 in
theorem second_packet_leading_log_base_le_at_scale
    {μ z T Bflow Cflow Cnext P a₀ Θ ε : ℝ}
    (hz : 1 ≤ z) (_hμ : 0 < μ) (mach : μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4))
    (hT : 0 ≤ T) (time : T ≤ μ⁻¹) (hFlow : 0 ≤ Cflow) (flowCost : Bflow ≤ Cflow*(1+z^2))
    (hNext : 0 ≤ Cnext)
    (hP : P ∈ Icc 0 (Real.exp (z^2))) (hMean : a₀ ∈ Icc 0 (Real.exp (35*z^2)))
    (hΘ : Θ ∈ Icc 0 (4*z^12)) (hε : 0 < ε) (epsCost : ε⁻¹ ≤ 2*Real.exp (z/2)) :
    secondPacketLeadingLogBase Bflow (Cnext*(outerFastScale z 2)^(7/16:ℝ))
      T P a₀ Θ ε (Real.exp (-8*z^2)) ≤ (70+2*Cflow+Cnext)*z^2 := by
  have z₀ := zero_le_one.trans hz
  have hzSq : 1 ≤ z^2 := one_le_pow₀ hz
  have zz : z ≤ z^2 := by simpa only [pow_one] using pow_le_pow_right₀ hz (by decide : 1 ≤ 2)
  have pwr (b : ℝ) (hb : b ≤ 2) : z^b ≤ z^2 := by
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hz hb
  have timeExp : T ≤ Real.exp (z^2) :=
    time.trans (mach.trans (Real.exp_le_exp.mpr
      ((div_le_self (Real.rpow_nonneg z₀ _) (by norm_num)).trans (pwr _ (by norm_num)))))
  have hLogT := log_one_add_le_of_le_exp hT (sq_nonneg z) timeExp
  have hLogP := log_one_add_le_of_le_exp hP.1 (sq_nonneg z) hP.2
  have hLogA := log_one_add_le_of_le_exp hMean.1 (by positivity) hMean.2
  have hLogℓ : Real.log (1+(Real.exp (-8*z^2))⁻¹) ≤ 1+8*z^2 := by
    rw [← Real.exp_neg,show -(-8*z^2) = 8*z^2 by ring]
    exact log_one_add_le_of_le_exp (Real.exp_nonneg _) (by positivity) le_rfl
  have hLogΘ : Real.log (1+Θ) ≤ 4+12*z^2 := by
    have hZ : 1 ≤ z^12 := one_le_pow₀ hz
    have upper : 1+Θ ≤ 5*z^12 := by linarith only [hΘ.2,hZ]
    have h := Real.log_le_log (by positivity [hΘ.1] : 0 < 1+Θ) upper
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ (zero_lt_one.trans_le hz).ne'),Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_le_sub_one_of_pos (show 0 < (5:ℝ) by norm_num),
      Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hz),zz]
  have hLogε : Real.log (1+ε⁻¹) ≤ 2+z^2 := by
    have upper : 1+ε⁻¹ ≤ 3*Real.exp (z/2) := by
      linarith only [epsCost,Real.one_le_exp (div_nonneg z₀ (by norm_num : (0:ℝ) ≤ 2))]
    have h := Real.log_le_log (by positivity) upper
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h
    linarith only [h,Real.log_le_sub_one_of_pos (show 0 < (3:ℝ) by norm_num),zz,hzSq]
  have fast : (outerFastScale z 2)^(7/16:ℝ) = z^(7/4:ℝ) := by
    change ((z^2)^2)^(7/16:ℝ) = _
    rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul z₀]
    norm_num
  have next : Cnext*(outerFastScale z 2)^(7/16:ℝ) ≤ Cnext*z^2 := by
    rw [fast]
    exact mul_le_mul_of_nonneg_left (pwr _ (by norm_num)) hNext
  have flow : Bflow ≤ 2*Cflow*z^2 := calc
    _ ≤ Cflow*(1+z^2) := flowCost
    _ ≤ Cflow*(2*z^2) := mul_le_mul_of_nonneg_left (by linarith only [hzSq]) hFlow
    _ = _ := by ring
  unfold secondPacketLeadingLogBase
  nlinarith only [flow,next,hLogT,hLogP,hLogA,hLogΘ,hLogε,hLogℓ,hzSq]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 26000000 in
theorem eventually_centered_packet_leading_log_base_at_scale
    (Cflow Cnext CH : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ U R Bflow seedTime absolute budget : ℝ}
      {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    0 < μ → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) →
    FirstChildOnNextPacketWindow child U R Bflow Cnext →
    CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ →
    μ*child.target ≤ seedTime → budget ≤ 1 →
    let T := child.nextPacketStop
    let ℓ := Real.exp (-8*z^2)
    let L := μ*child.target
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    T ≤ μ⁻¹ → Bflow ≤ Cflow*(1+z^2) →
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
    (∀ τ ∈ Icc 0 L, ‖u 0 τ‖ ≤ (secondPacketHistoryLabelCap μ z Cnext CH)^34) →
    ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    secondPacketLeadingLogBase Bflow (Cnext*(outerFastScale z 2)^(7/16:ℝ)) T
      (secondPacketLowCoefficientCap μ z Cnext) ‖L⁻¹ • ξ‖ D.Θ D.ε ℓ ≤ (70+2*Cflow+Cnext)*z^2 := by
  let C := secondPacketHistoryActionConstant CH
  let K := 1+8*(C+1)*(4*C*(C+1)+1)
  let A₀ := 3+16*(37:ℝ)^3*K
  let γ := 2+3*((3:ℝ)^16*Cnext)
  have hc : 0 ≤ C := by unfold C secondPacketHistoryActionConstant; positivity
  have hK : 1 ≤ K := by
    unfold K
    exact le_add_of_nonneg_right (by positivity)
  have hA₀ : 1 ≤ A₀ := by
    unfold A₀
    have h : 0 ≤ 16*(37:ℝ)^3*K := by positivity [zero_le_one.trans hK]
    linarith only [h]
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_second_packet_distortion_budget (B := γ) hA₀]
    with z hz hzLarge
  intro μ U R Bflow seedTime absolute budget child Φ hμ mach window center clock small
    T ℓ L m₀ time flowCost hL hn ξ u hu past D F F₁ Z Z₁ geometry
  let P := secondPacketLowCoefficientCap μ z Cnext
  let P₀ := secondPacketHistoryLabelCap μ z Cnext CH
  have hP : 0 ≤ P := by unfold P secondPacketLowCoefficientCap; positivity
  have lower : P ≤ P₀ := by
    change P ≤ 2+P*K+Real.exp z
    linarith only [le_mul_of_one_le_right hP hK,Real.exp_pos z]
  have Plarge : P₀ ≤ Real.exp (z^2) := (second_packet_history_label_cap_growth hz hμ hNext mach CH).2.2.trans hzLarge
  have bound : ‖L⁻¹ • ξ‖ ≤ Real.exp (35*z^2) := calc
    _ ≤ P*P₀^34 := center.second_packet_prescribed_mean_bound hμ window hu past
    _ ≤ Real.exp (z^2)*(Real.exp (z^2))^34 :=
      mul_le_mul (lower.trans Plarge) (pow_le_pow_left₀ (hP.trans lower) Plarge 34) (by positivity) (by positivity)
    _ = _ := by rw [← pow_succ',← Real.exp_nat_mul]; norm_num
  have geom := geometry
  obtain ⟨_,_,_,_,_,_,_,_,_,epsEq,_,theta,_,_,_,_,_⟩ := geom
  have epsLower : Real.exp (-z/2)/2 ≤ D.ε := by
    rw [epsEq]
    exact (second_packet_prescribed_epsilon_bounds (z := z) child.couplingRange).1
  have epsInv : D.ε⁻¹ ≤ 2*Real.exp (z/2) := by
    have h := (inv_le_inv₀ D.epsilon_pos (by positivity : 0 < Real.exp (-z/2)/2)).2 epsLower
    rwa [inv_div,div_eq_mul_inv,← Real.exp_neg,neg_div,neg_neg] at h
  have hΘ : D.Θ ∈ Icc 0 (4*z^12) := ⟨D.Theta_pos.le,theta⟩
  have tpos : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  exact second_packet_leading_log_base_le_at_scale hz hμ mach tpos.le time hFlow flowCost hNext
    ⟨hP,lower.trans Plarge⟩ ⟨norm_nonneg _,bound⟩ hΘ D.epsilon_pos epsInv

set_option maxRecDepth 15000 in
set_option maxHeartbeats 26000000 in
theorem eventually_second_packet_leading_closed_spatial_at_scale
    (Cflow Cnext CH : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in atTop,
    ∀ {μ U R Bflow seedTime absolute budget ζ R' : ℝ}
      {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    0 < μ → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → 1 ≤ R' →
    FirstChildOnNextPacketWindow child U R Bflow Cnext →
    FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ →
    μ*child.target ≤ seedTime → budget ≤ 1 →
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let ℓ := Real.exp (-8*z^2)
    let L := μ*child.target
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let Y (p : SpaceTime) := (Φ p.1).symm p.2
    T ≤ μ⁻¹ → Bflow ≤ Cflow*(1+z^2) →
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
    (∀ τ ∈ Icc 0 L, ‖u 0 τ‖ ≤ (secondPacketHistoryLabelCap μ z Cnext CH)^34) →
    ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    let lead (p : ℝ × (Space × ℝ)) :=
      Angle.profile ℓ p.2.2 • ((μ * D.amplitude * SpatialCutoff.χ₀ (ℓ⁻¹ • Y (p.1,p.2.1))) •
        u (Y (p.1,p.2.1)) (μ*p.1))
    ∃ (g : Trace T ℝ) (H r A : ℝ), 0 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧
      Real.log (1+H)+Real.log r+A ≤ C*z^2 ∧
      (∀ t : I, g t = physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t))) ∧
      (∀ t, 0 < g t) ∧ (∀ t : I, (t:ℝ) ≤ child.target → g t = 1) ∧
      ∀ (t : I) m,
        let w := profileSlabTimeWordJet transverseLabelAngleAxis (D.amplitude*g t)⁻¹ lead 0 t m
        MemLp w 2 (profileCylinderMeasure (5/4) R') ∧
        lpNorm w 2 (profileCylinderMeasure (5/4) R') ≤ H*weight m A r ∧
        MemLp w ∞ (profileCylinderMeasure 0 R') ∧
        lpNorm w ∞ (profileCylinderMeasure 0 R') ≤ H*weight m A r := by
  obtain ⟨Cl,hCl,build⟩ := exists_second_packet_leading_closed_spatial_with_log_cost
  have hCl' : 0 < Cl*(70+2*Cflow+Cnext) := by positivity
  refine ⟨_,hCl',?_⟩
  filter_upwards [eventually_centered_packet_leading_log_base_at_scale Cflow Cnext CH hFlow hNext] with z price
  intro μ U R Bflow seedTime absolute budget ζ R' child Φ hμ hμ₁ mach hR window center clock small
    T I ℓ L m₀ Y time flowCost hL hn ξ u hu past D F F₁ Z Z₁ geometry lead
  have cost := price hμ mach window center.profile_particles clock small time flowCost hu past geometry
  obtain ⟨g,H,r,A,hH,hr,hA,paid,read,hg,hOld,spatial⟩ :=
    build hμ hR window center clock small hu geometry
  refine ⟨g,H,r,A,hH,hr,hA,(paid hμ₁).trans ?_,read,hg,hOld,spatial⟩
  exact (mul_le_mul_of_nonneg_left cost hCl.le).trans_eq (by ring)

end ChaplyginBlowup.Seed
