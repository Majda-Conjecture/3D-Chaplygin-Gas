import ChaplyginBlowup.OuterPacketHistoryLabelSchedule
import ChaplyginBlowup.SecondPacketPaymentAtActualScale

/-! After the second exact layer the background gradient grows like the
previous exponential shear. The prescribed time, support and old Newton
error still satisfy the frame-renewal tolerance at one Mach number. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic EulerPacketMovingFrame

/-- At a positive parent the clock is exactly the second-packet clock
with initial scale equal to the preceding fast scale. All fields and
the measured coupling and tilt in this identification are unchanged. -/
theorem eventually_outer_positive_packet_geometry_clock :
    ∀ᶠ z : ℝ in atTop, ∀ (j : ℕ) {μ : ℝ}, 0 < μ → ∀ parent : ExactOuterLayer μ z (j+1),
      let L := μ*parent.target
      let T := μ*parent.nextPacketTarget
      let S := μ*parent.nextPacketStop
      let a := parent.coupling
      let β := parent.tilt
      let A := outerShearSize z (j+1)
      let ε := Real.sqrt (a/A)
      let x := outerFrameScale z (j+2)
      let Θ := 4*(outerFastScale z j)^12
      a ∈ Icc (1/2:ℝ) 2 ∧ 0 < β ∧ β ≤ 1/16 ∧ 0 < ε ∧ ε ≤ 1 ∧ 2 ≤ x ∧
      2+(Real.sqrt β)⁻¹+x/Real.sqrt β ≤ Θ ∧ A = a/ε^2 ∧
      T = L+(ε/a)*(x/Real.sqrt β) ∧ T < S ∧ S ≤ T+(ε/a)*(Θ⁻¹)^60 := by
  obtain ⟨v₀,above⟩ := eventually_atTop.1 eventually_second_packet_geometry_clock
  filter_upwards [eventually_ge_atTop (max 1 v₀)] with z threshold
  intro j μ hμ parent
  let v := outerFastScale z j
  have large : v₀ ≤ v := ((le_max_right _ _).trans threshold).trans
    (initial_scale_le_outerFastScale ((le_max_left _ _).trans threshold) j)
  let same : ExactOuterLayer μ v 1 :=
    ⟨parent.flow,parent.target,parent.parentGradient,parent.normal,parent.amplitudeDirection,
      parent.normalUnit,parent.amplitudeUnit,parent.perpendicular,parent.couplingRange,parent.tiltRange,
      parent.solves,parent.odd,parent.weighted,parent.initialRegularity⟩
  exact above v large hμ same

/-- With the measured coupling in [1/2,2], pay the three errors for
every parent of index at least two, including the third packet.
The old background scale is the preceding exponential shear. -/
theorem eventually_outer_positive_packet_geometry_payment {D Cnext : ℝ} (hD : 0 < D)
    (hNext : 0 ≤ Cnext) (CH G₀ : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ (j : ℕ) (a : ℝ), a ∈ Icc (1/2:ℝ) 2 →
        let n := j+2
        let x := outerFastScale z (j+1)
        let Θ := 4*x^12
        let ε := Real.sqrt (a/outerShearSize z n)
        let E := (outerLayerFrequency z (j+1))^(-(1/4):ℝ)
        let ℓ := Real.exp (-8*outerFastScale z n)
        let P := outerPacketHistoryLabelCost μ z Cnext CH n
        let d := E+ℓ*P^36/ε
        let G := G₀*outerShearSize z (j+1)
        (256*(1000000*neighborStabilityConstant))*(ε*Θ*G^2+d)*Θ^60 ≤ ((outerFrameScale z n)^10)⁻¹ := by
  let K := 256*(1000000*neighborStabilityConstant)
  let C := K*((2*G₀^2+3)*4^61)
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge))
  have decay := (stretched_exponential_dominates_power (r := 1) (c := 1/4)
    (by norm_num) (by norm_num) (772:ℝ)).const_mul C
  rw [mul_zero] at decay
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 (decay.eventually_lt_const zero_lt_one)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  filter_upwards [fast.eventually (eventually_ge_atTop (max 8 x₀)),
    eventually_outer_history_label_power_at_mach hD hNext CH (by norm_num : (0:ℝ) ≤ 36) zero_lt_one]
    with μ threshold labels
  intro z j a ha n x Θ ε E ℓ P d G
  let v := outerFastScale z j
  have hz : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 8).trans ((le_max_left _ _).trans threshold)
  have seed : z ≤ v := initial_scale_le_outerFastScale hz j
  have hv : 8 ≤ v := ((le_max_left _ _).trans threshold).trans seed
  have hOne : 1 ≤ x := hz.trans (initial_scale_le_outerFastScale hz (j+1))
  have xp := zero_lt_one.trans_le hOne
  have hp : 0 ≤ v := (by norm_num : (0:ℝ) ≤ 8).trans hv
  have move : 2*v ≤ x/4 := by
    change 2*v ≤ v^2/4
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv) hp]
  have unused : x₀ ≤ x := ((le_max_right _ _).trans threshold).trans (initial_scale_le_outerFastScale hz (j+1))
  have small : C*(x^772*Real.exp (-x/4)) ≤ 1 := by
    simpa only [Real.rpow_one,Real.rpow_ofNat,show -(1/4:ℝ)*x = -x/4 by ring] using (hx₀ x unused).le
  have θ1 : 1 ≤ Θ := by
    change 1 ≤ 4*x^12
    linarith only [one_le_pow₀ hOne (n := 12)]
  have θ₀ := zero_le_one.trans θ1
  have ⟨lo,up⟩ := second_packet_prescribed_epsilon_bounds (z := x) ha
  change Real.exp (-x/2)/2 ≤ ε at lo
  change ε ≤ 2*Real.exp (-x/2) at up
  have εpos : 0 < ε := (by positivity : 0 < Real.exp (-x/2)/2).trans_le lo
  have inverse : ε⁻¹ ≤ 2*Real.exp (x/2) := calc
    _ ≤ (Real.exp (-x/2)/2)⁻¹ := (inv_le_inv₀ εpos (by positivity)).mpr lo
    _ = _ := by rw [show -x/2 = -(x/2) by ring,Real.exp_neg,div_eq_mul_inv,mul_inv_rev,inv_inv,inv_inv]
  obtain ⟨two,price⟩ := labels (j+1)
  change 36*Real.log P ≤ 1*x^2 at price
  rw [one_mul] at price
  have Ppos : 0 < P := (by norm_num : (0:ℝ) < 2).trans_le two
  have powered : P^36 ≤ Real.exp (x^2) := calc
    _ = Real.exp (36*Real.log P) := by rw [show (36:ℝ) = ((36:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log Ppos]
    _ ≤ _ := Real.exp_le_exp.mpr price
  let e := Real.exp (-x/4)
  have epos : 0 ≤ e := Real.exp_nonneg _
  have old : E ≤ e := by
    change (Real.exp (x^(3/2:ℝ)))^(-(1/4):ℝ) ≤ Real.exp (-x/4)
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have h : x ≤ x^(3/2:ℝ) := (Real.rpow_one x).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num))
    linarith only [h]
  have label : ℓ*P^36/ε ≤ 2*e := calc
    _ ≤ Real.exp (-8*x^2)*Real.exp (x^2)*(2*Real.exp (x/2)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left powered (Real.exp_nonneg _)) inverse
        (inv_nonneg.mpr εpos.le) (by positivity)
    _ = 2*Real.exp (-8*x^2+x^2+x/2) := by rw [Real.exp_add,Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [le_self_pow₀ hOne (by decide : (2:ℕ) ≠ 0),xp.le])) zero_le_two
  have low : ε*Θ*G^2 ≤ (2*G₀^2)*Θ*e := calc
    _ ≤ (2*Real.exp (-x/2))*Θ*(G₀*Real.exp v)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up θ₀) (sq_nonneg _)
    _ = (2*G₀^2)*Θ*Real.exp (-x/2+2*v) := by
      rw [Real.exp_add,show Real.exp (2*v) = (Real.exp v)^2 from Real.exp_nat_mul v 2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [move])) (by positivity)
  have sum : ε*Θ*G^2+d ≤ (2*G₀^2+3)*Θ*e := by
    dsimp only [d]
    nlinarith only [low,old,label,mul_le_mul_of_nonneg_right θ1 epos]
  change K*(ε*Θ*G^2+d)*Θ^60 ≤ ((x^4)^10)⁻¹
  rw [← pow_mul,← one_div]
  apply (le_div_iff₀ (pow_pos xp 40)).mpr
  calc
    _ ≤ K*((2*G₀^2+3)*Θ*e)*Θ^60*x^40 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sum hK) (pow_nonneg θ₀ _)) (pow_nonneg xp.le _)
    _ = C*(x^772*e) := by dsimp only [C,Θ]; rw [mul_pow,← pow_mul]; ring
    _ ≤ 1 := small

end ChaplyginBlowup.Seed
