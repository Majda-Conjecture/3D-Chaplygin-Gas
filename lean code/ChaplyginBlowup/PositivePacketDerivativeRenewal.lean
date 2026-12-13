import ChaplyginBlowup.PositivePacketSeedClockCurvature
import ChaplyginBlowup.PositivePacketMeasuredRadialEnvelope
import ChaplyginBlowup.OuterCorrectedSlowVelocityGradient
import ChaplyginBlowup.OuterMachQuarterFrequency
import ChaplyginBlowup.ExactOuterNextWindowOnCorrectedParticles

/-! The measured oscillatory, mean and Newton terms renew the physical gradient
bound with the same constant at every positive step, including its right face. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem MeasuredOuterPacketRadialEnvelope.velocity_increment_cap
    {μ u freq r Rmean Rcorr Dq : ℝ} {N : ℕ} {b : ℝ → ℝ}
    (bnd : MeasuredOuterPacketRadialEnvelope μ u freq r Rmean Rcorr Dq N b)
    (hμ : 0 ≤ μ) (hf : 4 ≤ freq) (charge : Real.exp ((u^2)^(5/8:ℝ)) ≤ freq) (cut : Dq+4 ≤ (N:ℝ)) :
    ∀ x, b x ≤ 2*(64*Real.exp 6+1)*μ*Real.exp u+4 := by
  obtain ⟨A,M,coeff,formula⟩ := bnd
  obtain ⟨C,_,paid,amp,mean⟩ := coeff.measured
  have one := (by norm_num : (1:ℝ) ≤ 4).trans hf
  have positive := zero_lt_one.trans_le one
  have cLe := paid.trans charge
  have ratio : C/freq ≤ 1 := (div_le_one positive).mpr cLe
  have mLe : M ≤ 1 := mean.trans ((div_le_one (sq_pos_of_pos positive)).mpr
    (cLe.trans (le_self_pow₀ one (by decide : (2:ℕ) ≠ 0))))
  have newton : freq^(-(N:ℝ)+Dq) ≤ freq⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le one (by linarith only [cut] : -(N:ℝ)+Dq ≤ -1)).trans_eq (Real.rpow_neg_one freq)
  have corrLe : 6*freq^(-(N:ℝ)+Dq) ≤ 2 := (mul_le_mul_of_nonneg_left newton (by norm_num)).trans
    (by rw [← div_eq_mul_inv]; exact (div_le_iff₀ positive).mpr (by linarith only [hf]))
  intro x
  have weight (R : ℝ) : radialPowerEnvelope (5/4) R x ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (by norm_num : -(5/4:ℝ) ≤ 0)
  have osc : A*(Iio (2*r)).indicator (fun _ => (1:ℝ)) x ≤ 2*(64*Real.exp 6+1)*μ*Real.exp u+1 := by
    by_cases hx : x ∈ Iio (2*r)
    · rw [indicator_of_mem hx,mul_one]
      exact amp.trans (add_le_add le_rfl ratio)
    · rw [indicator_of_notMem hx,mul_zero]
      positivity
  have avg := (mul_le_mul_of_nonneg_right mLe (radialPowerEnvelope_pos (5/4) Rmean x).le).trans
    (by simpa only [one_mul] using weight Rmean)
  have tail := (mul_le_mul_of_nonneg_right corrLe (radialPowerEnvelope_pos (5/4) Rcorr x).le).trans
    (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) (weight Rcorr))
  rw [formula]
  linarith only [osc,avg,tail]

/-- The Mach neighbourhood and the constant for the next velocity gradient are
uniform in the layer, provided the inputs describe that same finite update. -/
theorem eventually_closed_slow_velocity_gradient_of_measured_packet {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
    ∀ {n q k N : ℕ} {K cost U R B Cnext packetR Rmean Rcorr Dq aw err : ℝ}
      {parent : ExactOuterLayer μ z (n+1)} {child : ExactOuterLayer μ z (n+2)}
      {Φ : ℝ → Space ≃ₜ Space} {trial : SpaceTime → SoundState}
      (_window : OuterParentOnNextWindow parent U R B Cnext Φ)
      (step : ExactOuterLayerUpdate q K cost parent child)
      (corr : ClosedSeedNewtonSolution trial parent.nextPacketStop aw Rcorr err k),
      child.flow = corr.flow → OuterClosedSlowVelocityGradient μ U (outerShearSize z (n+1)) parent.flow →
      Dq+4 ≤ (N:ℝ) →
      MeasuredOuterPacketRadialEnvelope μ (outerFastScale z (n+1)) (outerLayerFrequency z (n+1))
        packetR Rmean Rcorr Dq N step.envelope →
      OuterClosedSlowVelocityGradient μ parent.nextPacketStop (outerShearSize z (n+2)) child.flow := by
  obtain ⟨Z,_,closed⟩ := exists_closed_radial_gradient_on_same_newton_child
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  filter_upwards [self_mem_nhdsWithin,fast.eventually (eventually_ge_atTop (max Z 3)),
    eventually_outer_radial_frequency_payments hD 1 0,eventually_outer_quarter_frequency_pays_mach_inverse hD zero_lt_one]
    with μ positive large pays scale
  intro z n q k N K cost U R B Cnext packetR Rmean Rcorr Dq aw err parent child Φ trial window step corr same old cut measured
  have hμ : 0 < μ := positive
  let u := outerFastScale z (n+1)
  let f := outerLayerFrequency z (n+1)
  let Q := Real.exp (u^(3/2:ℝ)/4)
  have fpos : 0 < f := Real.exp_pos _
  obtain ⟨_,oneQ,power,mass,_⟩ := scale (n+1)
  have four : 4 ≤ f := by linarith only [(div_le_iff₀ fpos).mp mass]
  have coef : Real.exp ((u^2)^(5/8:ℝ)) ≤ Q := by simpa only [one_mul] using (pays (n+1)).2.1
  have qLe : Q ≤ f := (le_self_pow₀ oneQ (by decide : (4:ℕ) ≠ 0)).trans_eq power
  have bnd := measured.velocity_increment_cap hμ.le four (coef.trans qLe) cut
  have closedBound := closed step corr hμ ((le_max_left _ _).trans large) same
  obtain ⟨doubles,mach⟩ := outer_positive_slow_gradient_scales ((le_max_right _ _).trans large) (scale 0).1 n
  intro t x M
  let J := fderiv ℝ (child.flow.v t) x
  let P := fderiv ℝ (parent.flow.v t) x
  let A := outerShearSize z (n+2)
  let lead := 2*(64*Real.exp 6+1)
  have oldAt : ‖μ⁻¹ • P‖ ≤ outerPacketVelocityGradientCost*outerShearSize z (n+1) :=
    (old ⟨t,t.2.1,t.2.2.trans window.stop_inside.le⟩ x).1
  have youngSmooth : ContDiff ℝ ∞ (child.flow.v t) := by
    rw [same]
    exact corr.closedSmooth.fst.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨t.2,trivial⟩)
  have parentSmooth : ContDiff ℝ ∞ (parent.flow.v t) :=
    window.smooth.fst.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨t.2,trivial⟩)
  have near := (le_add_of_nonneg_right (norm_nonneg _)).trans (closedBound t t.2 x)
  rw [fderiv_fun_sub ((youngSmooth.differentiable (by simp)) x) ((parentSmooth.differentiable (by simp)) x)] at near
  have delta : ‖J-P‖ ≤ lead*μ*A+4 := near.trans (bnd ‖x‖)
  have scaled : ‖μ⁻¹ • (J-P)‖ ≤ lead*A+4*μ⁻¹ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
    exact (mul_le_mul_of_nonneg_left delta (inv_nonneg.mpr hμ.le)).trans_eq (by field_simp [hμ.ne'])
  change 2*outerShearSize z (n+1) ≤ A at doubles
  change μ⁻¹ ≤ A at mach
  have base := oldAt.trans (mul_le_mul_of_nonneg_left
    (show outerShearSize z (n+1) ≤ A/2 by linarith only [doubles]) outerPacketVelocityGradientCost_pos.le)
  have bound : ‖M‖ ≤ outerPacketVelocityGradientCost*A := calc
    _ = ‖μ⁻¹ • (J-P)+μ⁻¹ • P‖ := by rw [← smul_add μ⁻¹ (J-P) P,sub_add_cancel]
    _ ≤ (lead*A+4*μ⁻¹)+outerPacketVelocityGradientCost*(A/2) := (norm_add_le _ _).trans (add_le_add scaled base)
    _ ≤ (lead*A+4*A)+outerPacketVelocityGradientCost*(A/2) := add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left mach (by norm_num))) le_rfl
    _ = _ := by dsimp only [lead,outerPacketVelocityGradientCost]; ring
  exact ⟨bound,(spatialMatrixFrobeniusNorm_le_two_opNorm M).trans (mul_le_mul_of_nonneg_left bound zero_le_two)⟩

/-- A fixed absolute Hessian constant for the actual second layer and
subsequent positive updates. -/
def outerPositiveHistoryHessianCap (CH : ℝ) : ℝ :=
  max (CH+outerPacketHessianCost) (2*outerPositivePacketHessianCost)

/-- A single absolute constant absorbs both the old Hessian and the new
increment when the scheduled shears double. -/
theorem positive_packet_absolute_hessian_step_le {z Cold K : ℝ} {n : ℕ}
    (hK : 0 ≤ K) (old : Cold ≤ K) (charge : 2*outerPositivePacketHessianCost ≤ K)
    (grows : 2*outerShearSize z n ≤ outerShearSize z (n+2)) :
    Cold*outerShearSize z n*outerShearSize z (n+1)+outerPositivePacketHessianCost*outerShearSize z (n+1)*outerShearSize z (n+2) ≤
      K*outerShearSize z (n+1)*outerShearSize z (n+2) := by
  let a := outerShearSize z n
  let b := outerShearSize z (n+1)
  let c := outerShearSize z (n+2)
  have ha : 0 ≤ a := by
    cases n with
    | zero => change 0 ≤ (z^4)^1000; positivity
    | succ n => exact Real.exp_nonneg _
  have hb : 0 ≤ b := Real.exp_nonneg _
  have hc : 0 ≤ c := Real.exp_nonneg _
  have earlier : Cold*a ≤ (K/2)*c := calc
    _ ≤ K*a := mul_le_mul_of_nonneg_right old ha
    _ = (K/2)*(2*a) := by ring
    _ ≤ (K/2)*c := mul_le_mul_of_nonneg_left grows (div_nonneg hK zero_le_two)
  have next : outerPositivePacketHessianCost ≤ K/2 := by linarith only [charge]
  change Cold*a*b+outerPositivePacketHessianCost*b*c ≤ K*b*c
  calc
    _ ≤ (K/2)*c*b+(K/2)*b*c := add_le_add (mul_le_mul_of_nonneg_right earlier hb)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right next hb) hc)
    _ = _ := by ring

/-- The predecessor and increment are evaluated on the same shorter slab.
The absolute constant stays fixed as the signed charge is added on the seed clock. -/
theorem SlowPacketHistoryCurvature.renew_positive_hessian
    {μ z U S Cold K B : ℝ} {n : ℕ} {parent : ExactOuterLayer μ z (n+1)} {child : Flow}
    (prior : SlowPacketHistoryCurvature μ (μ*U) S (Cold*outerShearSize z n*outerShearSize z (n+1)) B parent.flow)
    (measured : PositivePacketHessianIncrement parent child)
    (hμ : 0 < μ) (window : parent.nextPacketStop ≤ U) (hK : 0 ≤ K) (old : Cold ≤ K)
    (charge : 2*outerPositivePacketHessianCost ≤ K) (grows : 2*outerShearSize z n ≤ outerShearSize z (n+2)) :
    SlowPacketHistoryCurvature μ (μ*parent.nextPacketStop) S (K*outerShearSize z (n+1)*outerShearSize z (n+2))
      (B+S^2*outerPositivePacketHessianCharge μ z (n+1)) child := by
  have joint := prior.add_physical_increment measured hμ (mul_le_mul_of_nonneg_left window hμ.le)
    (outerPositivePacketHessianCharge_nonneg μ z (n+1))
  exact joint.mono_bounds (positive_packet_absolute_hessian_step_le hK old charge grows) le_rfl

end ChaplyginBlowup.Seed
