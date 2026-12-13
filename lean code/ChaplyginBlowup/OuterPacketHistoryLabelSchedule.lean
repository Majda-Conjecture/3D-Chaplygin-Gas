import ChaplyginBlowup.OuterPacketMaterialAmplitude

/-! The measured history coefficient in a positive packet costs only
the preceding derivative class. The two inverse cutoff scales are
added separately when paying the finite order at the prescribed frequency. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem initial_scale_le_outerFastScale {z : ℝ} (hz : 1 ≤ z) (j : ℕ) :
    z ≤ outerFastScale z j := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih.trans (le_self_pow₀ (hz.trans ih) (by decide : (2:ℕ) ≠ 0))

/-- On every positive parent the logarithm of the actual history label
constant costs at most a fixed multiple of the next packet's y^(7/16).
The Mach clock contributes log(μ⁻¹) and the old shear contributes log(A).
The constant is chosen before the Mach number and the layer. -/
theorem exists_outer_history_label_log_bound {D Cnext : ℝ} (hD : 0 < D)
    (hNext : 0 ≤ Cnext) (CH : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {μ z : ℝ}, 0 < μ → 1 ≤ z →
      Real.log (μ⁻¹) ≤ (4*D)*Real.log z → ∀ j : ℕ,
      let P := outerPacketHistoryLabelCost μ z Cnext CH (j+1)
      2 ≤ P ∧ Real.log P ≤ C*(outerFastScale z (j+2))^(7/16:ℝ) := by
  let c := outerPacketHistoryActionCost CH
  let K := 1+8*(c+1)*(4*c*(c+1)+1)
  let G := 3+16*37^3*K
  have hc : 0 ≤ c := zero_le_one.trans (one_le_outerPacketHistoryActionCost CH)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hG : 1 ≤ G := by dsimp only [G]; linarith only [hK]
  refine ⟨G+8*D+3*(3:ℝ)^16*Cnext+1,by linarith only [hG,hD,hNext],?_⟩
  intro μ z hμ hz clock j P
  let v := outerFastScale z j
  let W := (outerFastScale z (j+2))^(7/16:ℝ)
  let M := 4*D*W
  let t := (3:ℝ)^16*(Cnext*W)
  have seed : z ≤ v := initial_scale_le_outerFastScale hz j
  have hv : 1 ≤ v := hz.trans seed
  have hv₀ : 0 ≤ v := zero_le_one.trans hv
  have power : W = v^(7/4:ℝ) := by
    change ((v^2)^2)^(7/16:ℝ) = _
    rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul hv₀]
    norm_num
  have vW : v ≤ W := calc
    v = v^(1:ℝ) := (Real.rpow_one v).symm
    _ ≤ v^(7/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
    _ = W := power.symm
  have oneW : 1 ≤ W := hv.trans vW
  have hW : 0 ≤ W := zero_le_one.trans oneW
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have inv : μ⁻¹ ≤ Real.exp M := by
    rw [← Real.exp_log (inv_pos.mpr hμ)]
    exact Real.exp_le_exp.mpr (clock.trans (mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hz)).trans
        ((sub_le_self z zero_le_one).trans (seed.trans vW))) (by positivity)))
  have oneM := Real.one_le_exp hM
  have onet := Real.one_le_exp ht
  have scales : 1+μ⁻¹ ≤ 2*Real.exp M := by linarith only [oneM,inv]
  have jac : 1+36*Real.exp t ≤ 37*Real.exp t := by linarith only [onet]
  have low : outerPacketLowLabelCost μ (outerFastScale z (j+2)) Cnext ≤
      (16*37^3)*Real.exp (2*M+3*t) := calc
    _ ≤ 4*(2*Real.exp M)^2*(37*Real.exp t)^3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scales 2) (by norm_num))
        (pow_le_pow_left₀ (by positivity) jac 3) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.exp_add,show Real.exp (2*M) = (Real.exp M)^2 from Real.exp_nat_mul M 2,
        show Real.exp (3*t) = (Real.exp t)^3 from Real.exp_nat_mul t 3]
      ring
  let E := Real.exp (2*M+3*t+v)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have base : Real.exp (2*M+3*t) ≤ E := Real.exp_le_exp.mpr (le_add_of_nonneg_right hv₀)
  have shear : Real.exp v ≤ E := Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))
  have positive : 0 ≤ outerPacketLowLabelCost μ (outerFastScale z (j+2)) Cnext := by
    unfold outerPacketLowLabelCost
    positivity
  change 2 ≤ 2+outerPacketLowLabelCost μ (outerFastScale z (j+2)) Cnext*K+Real.exp v ∧ _
  have two := (le_add_of_nonneg_right (mul_nonneg positive hK) :
      2 ≤ 2+outerPacketLowLabelCost μ (outerFastScale z (j+2)) Cnext*K).trans
    (le_add_of_nonneg_right (Real.exp_nonneg v))
  have major : P ≤ G*E := calc
    _ ≤ 2*E + ((16*37^3)*E)*K + E :=
      add_le_add (add_le_add (by linarith only [hE]) (mul_le_mul_of_nonneg_right
        (low.trans (mul_le_mul_of_nonneg_left base (by norm_num))) hK)) shear
    _ = _ := by dsimp only [G]; ring
  refine ⟨two,(Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) two) major).trans ?_⟩
  rw [Real.log_mul (zero_lt_one.trans_le hG).ne' (Real.exp_pos _).ne',Real.log_exp]
  have boundG : Real.log G ≤ G*W :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hG)).trans
      ((sub_le_self G zero_le_one).trans (le_mul_of_one_le_right (zero_le_one.trans hG) oneW))
  change _ ≤ (G+8*D+3*(3:ℝ)^16*Cnext+1)*W
  dsimp only [M,t]
  linarith only [boundG,vW]

theorem log_mach_inverse_on_outer_initial_scale {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) :
    Real.log (μ⁻¹) = (4*D)*Real.log ((μ^(-1/D))^(1/4:ℝ)) := by
  rw [Real.log_inv,Real.log_rpow (Real.rpow_pos_of_pos hμ _),Real.log_rpow hμ]
  field_simp [hD.ne']

/-- Every fixed power of the measured label bound is absorbed by any
fixed positive fraction of the logarithmic cutoff scale, simultaneously
for all positive parents at the one manuscript Mach number. -/
theorem eventually_outer_history_label_power_at_mach {D Cnext b η : ℝ}
    (hD : 0 < D) (hNext : 0 ≤ Cnext) (CH : ℝ) (hb : 0 ≤ b) (hη : 0 < η) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ j : ℕ, let P := outerPacketHistoryLabelCost μ z Cnext CH (j+1)
        2 ≤ P ∧ b*Real.log P ≤ η*outerFastScale z (j+1) := by
  obtain ⟨C,_,bound⟩ := exists_outer_history_label_log_bound hD hNext CH
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  have root := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp fast
  filter_upwards [self_mem_nhdsWithin,fast.eventually (eventually_ge_atTop (1:ℝ)),
    root.eventually (eventually_ge_atTop (b*C/η))] with μ positive hz paid
  intro z j P
  have hμ : 0 < μ := positive
  let s := outerFastScale z (j+1)
  have seed : z ≤ s := initial_scale_le_outerFastScale hz (j+1)
  have hs := hz.trans seed
  have hs₀ := zero_lt_one.trans_le hs
  have ⟨two,price⟩ := bound hμ hz (log_mach_inverse_on_outer_initial_scale hD hμ).le j
  have weight : (outerFastScale z (j+2))^(7/16:ℝ) = s^(7/8:ℝ) := by
    change (s^2)^(7/16:ℝ) = _
    rw [← Real.rpow_natCast,← Real.rpow_mul hs₀.le]
    norm_num
  have reserve : b*C ≤ η*s^(1/8:ℝ) := (div_le_iff₀ hη).mp
    (paid.trans (Real.rpow_le_rpow (zero_le_one.trans hz) seed (by norm_num))) |>.trans_eq (mul_comm _ _)
  refine ⟨two,?_⟩
  calc
    _ ≤ b*(C*s^(7/8:ℝ)) := mul_le_mul_of_nonneg_left (price.trans_eq (congrArg (C*·) weight)) hb
    _ = (b*C)*s^(7/8:ℝ) := (mul_assoc _ _ _).symm
    _ ≤ (η*s^(1/8:ℝ))*s^(7/8:ℝ) := mul_le_mul_of_nonneg_right reserve (Real.rpow_nonneg hs₀.le _)
    _ = η*s := by rw [mul_assoc,← Real.rpow_add hs₀]; norm_num

end ChaplyginBlowup.Seed
