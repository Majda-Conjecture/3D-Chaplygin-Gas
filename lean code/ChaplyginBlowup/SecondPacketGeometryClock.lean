import ChaplyginBlowup.ExactOuterNextPacketWindow
import ChaplyginBlowup.OuterSummationBounds

/-! The second physical target and stop satisfy the comparison horizon
at the previous packet's actual measured coupling and tilt. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem eventually_second_packet_short_extension :
    ∀ᶠ z : ℝ in atTop, 6*outerSlowWidth z 2 ≤ Real.exp (-z/2)/2*((4*z^12)⁻¹)^60 := by
  let c := 12*(4:ℝ)^60
  have limit : Tendsto (fun z : ℝ => c*(z^(744:ℕ)*Real.exp (-(z^2)/4))) atTop (𝓝 0) := by
    have decay := (stretched_exponential_dominates_power (r := 2) (c := 1/4)
      (by norm_num) (by norm_num) (744:ℝ)).const_mul c
    rw [mul_zero] at decay
    apply decay.congr
    intro z
    rw [Real.rpow_ofNat,Real.rpow_ofNat,show -(1/4:ℝ)*z^2 = -(z^2)/4 by ring]
  filter_upwards [eventually_ge_atTop (2:ℝ),limit.eventually_lt_const zero_lt_one] with z hz paid
  have zp : 0 < z := zero_lt_two.trans_le hz
  have θ : 0 < 4*z^12 := by positivity
  have rate : -(z^2)/2+z/2 ≤ -(z^2)/4 := by nlinarith only [mul_le_mul_of_nonneg_left hz zp.le]
  rw [inv_pow,← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos θ _)).mpr
  apply (mul_le_mul_iff_of_pos_right (show 0 < 2*Real.exp (z/2) by positivity)).mp
  calc
    _ = c*(z^(744:ℕ)*Real.exp (-(z^2)/2+z/2)) := by
      change (6*((z^2)^12*Real.exp (-(z^2)/2)))*(4*z^12)^60*(2*Real.exp (z/2)) = _
      rw [Real.exp_add,mul_pow,← pow_mul,← pow_mul]
      dsimp only [c]
      ring
    _ ≤ c*(z^(744:ℕ)*Real.exp (-(z^2)/4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr rate) (pow_nonneg zp.le _))
        (by dsimp only [c]; positivity)
    _ ≤ 1 := paid.le
    _ = (Real.exp (-z/2)/2)*(2*Real.exp (z/2)) := by
      rw [show -z/2 = -(z/2) by ring,Real.exp_neg]
      field_simp

set_option maxHeartbeats 12000000 in
theorem eventually_second_packet_geometry_clock :
    ∀ᶠ z : ℝ in atTop, ∀ {μ : ℝ}, 0 < μ → ∀ child : ExactOuterLayer μ z 1,
      let L := μ*child.target
      let T := μ*child.nextPacketTarget
      let S := μ*child.nextPacketStop
      let a := child.coupling
      let β := child.tilt
      let A := outerShearSize z 1
      let ε := Real.sqrt (a/A)
      let x := outerFrameScale z 2
      let Θ := 4*z^12
      a ∈ Icc (1/2:ℝ) 2 ∧ 0 < β ∧ β ≤ 1/16 ∧ 0 < ε ∧ ε ≤ 1 ∧ 2 ≤ x ∧
      2+(Real.sqrt β)⁻¹+x/Real.sqrt β ≤ Θ ∧ A = a/ε^2 ∧
      T = L+(ε/a)*(x/Real.sqrt β) ∧ T < S ∧ S ≤ T+(ε/a)*(Θ⁻¹)^60 := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_second_packet_short_extension] with z hz short
  intro μ hμ child L T S a β A ε x Θ
  have hz₁ : 1 ≤ z := one_le_two.trans hz
  have hz₀ : 0 < z := zero_lt_two.trans_le hz
  have hA : 0 < A := Real.exp_pos z
  have hA₂ : 2 ≤ A := (show (2:ℝ) ≤ z+1 by linarith only [hz]).trans (Real.add_one_le_exp z)
  have ha : a ∈ Icc (1/2:ℝ) 2 := child.couplingRange
  have aPos := (by norm_num : (0:ℝ) < 1/2).trans_le ha.1
  have beta : β*(z^4)^2 ∈ Icc (1/2:ℝ) 2 := child.tiltRange
  have bPos : 0 < β := pos_of_mul_pos_left ((by norm_num : (0:ℝ) < 1/2).trans_le beta.1) (sq_nonneg _)
  have z4 : 0 < z^4 := pow_pos hz₀ _
  have bLower : (1/2:ℝ)/(z^4)^2 ≤ β := (div_le_iff₀ (sq_pos_of_pos z4)).mpr beta.1
  have bUpper : β ≤ 1/16 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos z4)
    have large : (32:ℝ) ≤ (z^4)^2 := by
      rw [← pow_mul]
      exact (by norm_num : (32:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ zero_le_two hz 8)
    exact beta.2.trans (show (2:ℝ) ≤ (1/16)*(z^4)^2 by linarith only [large])
  have ep : 0 < ε := Real.sqrt_pos.mpr (div_pos aPos hA)
  have eOne : ε ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by
    rw [one_pow]
    exact (div_le_one hA).mpr (ha.2.trans hA₂)⟩
  have xFormula : x = z^8 := by
    change (z^2)^4 = _
    rw [← pow_mul]
  have hx : 2 ≤ x := by
    rw [xFormula]
    exact (by norm_num : (2:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ zero_le_two hz 8)
  have sqrtLower : (1/2:ℝ)/z^4 ≤ Real.sqrt β := (Real.le_sqrt (by positivity) bPos.le).mpr
    (calc
      ((1/2:ℝ)/z^4)^2 = (1/2:ℝ)^2/(z^4)^2 := div_pow _ _ _
      _ ≤ (1/2:ℝ)/(z^4)^2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ ≤ β := bLower)
  have invBound : (Real.sqrt β)⁻¹ ≤ 2*z^4 := (inv_anti₀ (by positivity) sqrtLower).trans_eq
    (by field_simp [z4.ne'])
  have widthTheta : 2+(Real.sqrt β)⁻¹+x/Real.sqrt β ≤ Θ := calc
    _ ≤ 2+2*z^4+x*(2*z^4) := add_le_add (add_le_add le_rfl invBound) (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left invBound (zero_le_two.trans hx))
    _ ≤ Θ := by
      have xPow : x*z^4 = z^12 := by rw [xFormula,← pow_add]
      have one : (1:ℝ) ≤ z^4 := one_le_pow₀ hz₁
      have large := mul_le_mul_of_nonneg_right hx z4.le
      rw [xPow] at large
      dsimp only [Θ]
      rw [show x*(2*z^4) = 2*z^12 from (by rw [← xPow]; ring)]
      linarith only [large,one]
  have relation : ε^2 = a/A := Real.sq_sqrt (div_nonneg aPos.le hA.le)
  have shear : A = a/ε^2 := by
    rw [relation]
    field_simp [aPos.ne',hA.ne']
  have aRoot := Real.sqrt_pos.mpr aPos
  have ARoot := Real.sqrt_pos.mpr hA
  have bRoot := Real.sqrt_pos.mpr bPos
  have rescale : ε/a = (Real.sqrt a*Real.sqrt A)⁻¹ := by
    change Real.sqrt (a/A)/a = _
    rw [Real.sqrt_div aPos.le]
    field_simp [aPos.ne',aRoot.ne',ARoot.ne']
    exact Real.sq_sqrt aPos.le
  have clock : T = L+(ε/a)*(x/Real.sqrt β) := by
    change μ*(child.target+(x/Real.sqrt (β*a*A))/μ) = _
    rw [mul_add,show μ*((x/Real.sqrt (β*a*A))/μ) = x/Real.sqrt (β*a*A) by field_simp,
      rescale,Real.sqrt_mul (mul_nonneg bPos.le aPos.le),Real.sqrt_mul bPos.le]
    field_simp [aRoot.ne',ARoot.ne',bRoot.ne']
    ring
  have valueA : Real.sqrt A = Real.exp (z/2) := calc
    _ = Real.sqrt ((Real.exp (z/2))^2) := by
      congr 1
      change Real.exp z = (Real.exp (z/2))^2
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ = _ := Real.sqrt_sq (Real.exp_pos _).le
  have lowerE : Real.exp (-z/2)/2 ≤ ε/a := by
    rw [rescale,valueA,show -z/2 = -(z/2) by ring,Real.exp_neg,div_eq_mul_inv,mul_inv_rev]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.exp_nonneg _))
    apply inv_anti₀ aRoot
    exact Real.sqrt_le_iff.mpr ⟨zero_le_two,ha.2.trans (by norm_num)⟩
  have stop : S = T+6*outerSlowWidth z 2 := by
    change μ*(child.nextPacketTarget+6*outerSlowWidth z 2/μ) = _
    rw [mul_add]
    congr 1
    field_simp [hμ.ne']
  refine ⟨ha,bPos,bUpper,ep,eOne,hx,widthTheta,shear,clock,?_,?_⟩
  · rw [stop]
    exact lt_add_of_pos_right _ (mul_pos (by norm_num) (outerSlowWidth_pos hz₁ 2))
  · rw [stop]
    exact add_le_add le_rfl (short.trans (mul_le_mul_of_nonneg_right lowerE (by positivity)))

end ChaplyginBlowup.Seed
