import ChaplyginBlowup.OuterHistoryBounds
import ChaplyginBlowup.OuterPacketMomentAtFrequency
import ChaplyginBlowup.OuterRadialPacketMoments
import ChaplyginBlowup.OuterInductiveFeedbackBudget
import ChaplyginBlowup.OuterExactLayerHistory
import ChaplyginBlowup.OuterMachRadialCosts

/-! The radial estimate of §6.5 at the manuscript's variable orders.
The coefficient may have logarithm of order y^(5/8) and the radii have
logarithm of order y^(1/2). One Mach threshold covers all layers. -/

noncomputable section
open Set Filter Finset MeasureTheory
open scoped Topology ENNReal

namespace ChaplyginBlowup.Seed
open Acoustic

/-- At the single Mach number, the scheduled coefficient and both physical
weight radii fit in a quarter power of every prescribed frequency. -/
theorem eventually_outer_radial_frequency_payments {D : ℝ} (hD : 0 < D)
    (coefficientCost radiusCost : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ ^ (-1 / D)) ^ (1 / 4 : ℝ)
      ∀ j : ℕ, let u := outerFastScale z j
        let y := u ^ 2
        let quarter := Real.exp ((u ^ (3 / 2 : ℝ)) / 4)
        1 ≤ u ∧ Real.exp (coefficientCost * y ^ (5 / 8 : ℝ)) ≤ quarter ∧
          Real.exp (radiusCost * u) ≤ quarter := by
  let K := max 0 (max coefficientCost radiusCost)
  obtain ⟨threshold, above⟩ := eventually_atTop.1 (eventually_outerHistory_exponents zero_lt_one K)
  have xGrows := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hD)
  have zGrows := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp xGrows
  filter_upwards [zGrows.eventually (eventually_ge_atTop (max 1 threshold))] with μ large
  intro z j u y quarter
  have hz : 1 ≤ z := (le_max_left _ _).trans large
  have grows (n : ℕ) : z ≤ outerFastScale z n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      exact ih.trans (by simpa only [outerFastScale, sq] using
        le_mul_of_one_le_right (zero_le_one.trans (hz.trans ih)) (hz.trans ih))
  have hu : 1 ≤ u := hz.trans (grows j)
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have uy : u ≤ y := by simpa only [y, sq] using le_mul_of_one_le_right hu₀ hu
  have ly := (above y (((le_max_right _ _).trans large).trans ((grows j).trans uy))).1
  have power (p : ℝ) : y ^ p = u ^ (2 * p) := by
    change (u ^ 2) ^ p = u ^ (2 * p)
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu₀]
    norm_num
  rw [power (3 / 4), show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num] at ly
  have smaller : u ≤ y ^ (5 / 8 : ℝ) := by
    rw [power (5 / 8)]
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (1 : ℝ) ≤ 2 * (5 / 8)))
  have hK : 0 ≤ K := le_max_left _ _
  refine ⟨hu, Real.exp_le_exp.mpr (le_trans ?_ ly), Real.exp_le_exp.mpr (le_trans ?_ ly)⟩
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg (hu₀.trans uy) _)
  · exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hu₀).trans
      (mul_le_mul_of_nonneg_left smaller hK)

/-- The integrals use the measured envelope of this actual parent/child
update. Its order N, loss Dq, coefficient and radii may change at each
layer. The constant in the conclusion is independent of all of them. -/
theorem update_radial_moments_at_prescribed_frequency
    {μ z shear cost leading coefficient Rpacket Rmean Rcorr loss : ℝ}
    {j q N : ℕ} {parent : ExactOuterLayer μ z j} {child : ExactOuterLayer μ z (j+1)}
    (step : ExactOuterLayerUpdate q shear cost parent child)
    (hμ : 0 ≤ μ) (small : μ ≤ 1) (hLead : 0 ≤ leading)
    (packetPos : 0 < Rpacket) (meanPos : 0 < Rmean) (corrPos : 0 < Rcorr)
    (cut : loss + 4 ≤ (N : ℝ)) :
    let u := outerFastScale z j
    let freq := outerLayerFrequency z j
    let quarter := Real.exp ((u ^ (3 / 2 : ℝ)) / 4)
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    let price := outerLayerRadialCost (5*(leading+3)) z j
    1 ≤ u → 2*Rpacket ≤ Real.exp (-7*u) → Rmean ≤ quarter → Rcorr ≤ quarter →
    coefficient ≤ quarter →
    (∀ r ∈ Ioi (0 : ℝ), step.envelope r ≤
      (leading*μ*Real.exp u+coefficient/freq)*(Ico 0 (2*Rpacket)).indicator (fun _ => (1:ℝ)) r +
        (coefficient/freq^2)*radialPowerEnvelope (5/4) Rmean r +
        (coefficient*freq^(-(N:ℝ)+loss))*radialPowerEnvelope (5/4) Rcorr r) →
    eLpNorm step.envelope 1 ν ≤ ENNReal.ofReal price ∧
    eLpNorm step.envelope 4 ν ≤ ENNReal.ofReal price ∧
    ∀ T : ℝ, 0 ≤ T → eLpNorm step.envelope 1 ν +
      (ENNReal.ofReal T) ^ (3 / 4 : ℝ)*eLpNorm step.envelope 4 ν ≤
      ENNReal.ofReal (outerRadialClockCharge (5*(leading+3)) z T j) := by
  intro u freq quarter ν price hu support meanRadius corrRadius paid physical
  have fpos : 0 < freq := Real.exp_pos _
  have fone : 1 ≤ freq := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans hu) _)
  have qpos : 0 ≤ quarter := Real.exp_nonneg _
  have correction : coefficient*freq^(-(N:ℝ)+loss) ≤ quarter/freq^2 := calc
    _ ≤ quarter*freq^(-(N:ℝ)+loss) := mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg fpos.le _)
    _ ≤ quarter*freq^(-(2:ℝ)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le fone (by linarith only [cut])) qpos
    _ = _ := by rw [Real.rpow_neg fpos.le, Real.rpow_ofNat, div_eq_mul_inv]
  let d : Fin 3 → ℝ := ![leading*μ*Real.exp u+quarter/freq,quarter/freq^2,quarter/freq^2]
  let rad : Fin 3 → ℝ := ![2*Rpacket,Rmean,Rcorr]
  let B := outerPacketRadialEnvelope (5/4) d rad
  have nonneg (i : Fin 3) : 0 ≤ d i := by fin_cases i <;> dsimp [d] <;> positivity
  have pos (i : Fin 3) : 0 < rad i := by fin_cases i <;> dsimp [rad] <;> positivity
  have dominated : ∀ᵐ r ∂ν, ‖step.envelope r‖ ≤ B r := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (step.nonnegative r)]
    refine (physical r hr).trans ?_
    have indicatorNonneg : 0 ≤ (Ico 0 (2*Rpacket)).indicator (fun _ => (1:ℝ)) r := by
      by_cases h : r ∈ Ico 0 (2*Rpacket) <;> simp [h]
    change _ ≤ (leading*μ*Real.exp u+quarter/freq)*(Ico 0 (2*Rpacket)).indicator (fun _ => (1:ℝ)) r +
      (quarter/freq^2)*radialPowerEnvelope (5/4) Rmean r + (quarter/freq^2)*radialPowerEnvelope (5/4) Rcorr r
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (div_le_div_of_nonneg_right paid fpos.le)) indicatorNonneg)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right paid (sq_nonneg _))
        (radialPowerEnvelope_pos _ _ _).le))
      (mul_le_mul_of_nonneg_right correction (radialPowerEnvelope_pos _ _ _).le)
  have sumBound (p : ℝ) (hp : 1/4 ≤ p) (hp₁ : p ≤ 1) :
      (∑ i, d i*(rad i)^p) ≤ (leading+3)*Real.exp (-(1/2:ℝ)*u) := by
    rw [Fin.sum_univ_three]
    change (leading*μ*Real.exp u+quarter/freq)*(2*Rpacket)^p +
      (quarter/freq^2)*Rmean^p+(quarter/freq^2)*Rcorr^p ≤ _
    exact outerPacketMoment_at_quarter_frequency hu hμ small hLead hp hp₁
        (mul_nonneg zero_le_two packetPos.le) meanPos.le corrPos.le support meanRadius corrRadius
  have bound₁ := eLpNorm_outerPacketRadialEnvelope (a := 5/4) (p := 1) le_rfl (by simp) (by norm_num) d rad nonneg pos
  have bound₄ := eLpNorm_outerPacketRadialEnvelope (a := 5/4) (p := 4) (by norm_num) (by norm_num) (by norm_num) d rad nonneg pos
  simp only [ENNReal.toReal_one,ENNReal.toReal_ofNat,mul_one,div_one,Real.rpow_one] at bound₁ bound₄
  have h₁ : eLpNorm step.envelope 1 ν ≤ ENNReal.ofReal price := by
    refine (eLpNorm_mono_ae_real (p := 1) dominated).trans (bound₁.trans (ENNReal.ofReal_le_ofReal ?_))
    have s := sumBound 1 (by norm_num) le_rfl
    simp only [Real.rpow_one] at s
    norm_num at ⊢
    exact (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by dsimp [price,outerLayerRadialCost,u]; ring)
  have h₄ : eLpNorm step.envelope 4 ν ≤ ENNReal.ofReal price := by
    refine (eLpNorm_mono_ae_real (p := 4) dominated).trans (bound₄.trans (ENNReal.ofReal_le_ofReal ?_))
    have four : (1+((5/4:ℝ)*4-1)⁻¹)^(1/4:ℝ) ≤ 5 := by
      norm_num
      exact (Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 5/4) (by norm_num)).trans (by norm_num)
    have s : 0 ≤ ∑ i, d i*(rad i)^(1/4:ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (nonneg i) (Real.rpow_nonneg (pos i).le _)
    exact (mul_le_mul four (sumBound (1/4) le_rfl (by norm_num)) s (by norm_num)).trans_eq
      (by dsimp [price,outerLayerRadialCost,u]; ring)
  refine ⟨h₁,h₄,?_⟩
  intro T hT
  have hPrice : 0 ≤ price := mul_nonneg (by positivity) (Real.exp_nonneg _)
  calc
    _ ≤ ENNReal.ofReal price + (ENNReal.ofReal T) ^ (3 / 4 : ℝ) * ENNReal.ofReal price :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (ENNReal.ofReal T) ^ (3 / 4 : ℝ) from bot_le))
    _ = ENNReal.ofReal ((1 + T ^ (3 / 4 : ℝ)) * price) := by
      rw [add_mul,one_mul,ENNReal.ofReal_add hPrice (mul_nonneg (Real.rpow_nonneg hT _) hPrice),
        ENNReal.ofReal_mul (Real.rpow_nonneg hT _),ENNReal.ofReal_rpow_of_nonneg hT (by norm_num)]
    _ = _ := rfl

end ChaplyginBlowup.Seed
