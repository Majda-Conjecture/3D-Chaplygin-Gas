import ChaplyginBlowup.ClosedParticleSupportRadius
import ChaplyginBlowup.SecondPacketLabelCapGrowth

/-! The second packet's literal label ball is transported by the actual
first-child flow. The physical radius fits the radial budgets of §6.5. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

/-- At large second-packet scale, the strict lower exponent pays the distortion bound. -/
theorem eventually_second_packet_distortion_budget {A B : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ z : ℝ in atTop, A*Real.exp (B*z^(7/4:ℝ)) ≤ Real.exp (z^2) := by
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hLog : 0 ≤ Real.log A := Real.log_nonneg hA
  have lim := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul B
  rw [mul_zero] at lim
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Real.sqrt (2*Real.log A)),
    lim.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with z hz large small
  have zp := zero_lt_one.trans_le hz
  have half : Real.log A ≤ z^2/2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg (2*Real.log A)) large 2
    rw [Real.sq_sqrt (mul_nonneg zero_le_two hLog)] at h
    linarith only [h]
  have small' : B*z^(7/4:ℝ) ≤ z^2/2 := by
    have h := mul_le_mul_of_nonneg_right small.le (sq_nonneg z)
    change (B*z^(-(1/4):ℝ))*z^2 ≤ (1/2:ℝ)*z^2 at h
    rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add zp] at h
    norm_num at h
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_comm] using h
  rw [← Real.exp_log hA₀,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [half,small'])

set_option maxHeartbeats 12000000 in
theorem eventually_second_packet_physical_support (Cnext CH : ℝ) (hNext : 0 ≤ Cnext) :
    ∀ᶠ z : ℝ in atTop, ∀ {μ U R Bflow seedTime absolute budget ζ : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    0 < μ → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) →
    FirstChildOnNextPacketWindow child U R Bflow Cnext →
    FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime →
    let ℓ := Real.exp (-8*z^2)
    let A := outerShearSize z 2
    let T := child.nextPacketStop
    let K := closedFlowJacobianSup T Φ
    let radius := (ℓ/2)*K
    1 ≤ K ∧ K ≤ Real.exp (z^2) ∧ 0 < radius ∧
      (∀ t ∈ Icc 0 T, MapsTo (Φ t) (Metric.closedBall (0:Space) (ℓ/2)) (Metric.closedBall (0:Space) radius)) ∧
      Real.log radius ≤ -7*z^2 ∧ Real.log (A*radius) ≤ -3*z^2 ∧ Real.log (A^4*radius) ≤ -3*z^2 := by
  let C := secondPacketHistoryActionConstant CH
  let A₀ := 3+16*(37:ℝ)^3*(1+8*(C+1)*(4*C*(C+1)+1))
  let B := 2+3*((3:ℝ)^16*Cnext)
  have hC : 0 ≤ C := by unfold C secondPacketHistoryActionConstant; positivity
  have oneA : 1 ≤ A₀ := by
    change 1 ≤ 3+16*(37:ℝ)^3*(1+8*(C+1)*(4*C*(C+1)+1))
    have h : 0 ≤ 16*(37:ℝ)^3*(1+8*(C+1)*(4*C*(C+1)+1)) := by positivity
    linarith only [h]
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_second_packet_distortion_budget (B := B) oneA]
    with z hz distortion
  intro μ U R Bflow seedTime absolute budget ζ activationTime child Φ hμ mach window center ℓ A T K radius
  let P := secondPacketHistoryLabelCap μ z Cnext CH
  let P₀ := secondPacketLowCoefficientCap μ z Cnext
  have hP₀ : 0 ≤ P₀ := by unfold P₀ secondPacketLowCoefficientCap; positivity
  have leP : P₀ ≤ P := by
    change P₀ ≤ 2+P₀*(1+8*(C+1)*(4*C*(C+1)+1))+Real.exp z
    nlinarith only [mul_nonneg hP₀ (show 0 ≤ 8*(C+1)*(4*C*(C+1)+1) by positivity),Real.exp_pos z]
  have Pexp : P ≤ Real.exp (z^2) :=
    (second_packet_history_label_cap_growth hz hμ hNext mach CH).2.2.trans distortion
  have ht : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have hl : 0 < ℓ := Real.exp_pos _
  have coeff := center.1.low_label_coefficients hμ window
  have fixes := center.2.2.1
  obtain ⟨_,_,_,initial,_,smooth,_,_,_,_,_,_,_⟩ := center.1
  have hJ (t : Icc (0:ℝ) T) (a : Space) :
      ‖velocityJacobian (fun w : SpaceTime => Φ w.1 w.2) (t,a)‖ ≤ P := by
    have hTime : μ*(t : ℝ) ∈ Icc 0 (μ*T) :=
      ⟨mul_nonneg hμ.le t.property.1,mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩
    have raw := ((coeff (μ*t) hTime).1 a).1
    change ‖fderiv ℝ (fun y => Φ ((μ*(t:ℝ))/μ) y) a‖ ≤ P₀ at raw
    rw [show μ*(t:ℝ)/μ = t by field_simp [hμ.ne']] at raw
    exact raw.trans leP
  obtain ⟨kOne,kCap,ball⟩ := closed_particle_support_radius (ℓ := ℓ) ht.le Φ initial smooth
    (fun t h => (fixes t h).1) hJ
  have kExp : K ≤ Real.exp (z^2) := kCap.trans Pexp
  have rad : 0 < radius := mul_pos (div_pos hl zero_lt_two) (zero_lt_one.trans_le kOne)
  have bound : radius ≤ Real.exp (-7*z^2) := calc
    _ ≤ ℓ*K := mul_le_mul_of_nonneg_right (half_le_self hl.le) (zero_le_one.trans kOne)
    _ ≤ ℓ*Real.exp (z^2) := mul_le_mul_of_nonneg_left kExp hl.le
    _ = _ := by dsimp only [ℓ]; rw [← Real.exp_add]; congr 1; ring
  have logR := Real.log_le_log rad bound
  rw [Real.log_exp] at logR
  have sz : A = Real.exp (z^2) := rfl
  refine ⟨kOne,kExp,rad,ball,logR,?_,?_⟩
  · rw [sz,Real.log_mul (Real.exp_pos _).ne' rad.ne',Real.log_exp]
    linarith only [logR,sq_nonneg z]
  · rw [sz,Real.log_mul (pow_ne_zero _ (Real.exp_pos _).ne') rad.ne',Real.log_pow,Real.log_exp]
    norm_num
    linarith only [logR]

end ChaplyginBlowup.Seed
