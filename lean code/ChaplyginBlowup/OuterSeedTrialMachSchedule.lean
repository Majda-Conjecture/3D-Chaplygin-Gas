import ChaplyginBlowup.SeedMachRange
import ChaplyginBlowup.OuterSeedResidualCoercivityBudget

/-! One small-Mach interval pays the original time, frequency, low-order
trial margins and the leading/tail separation of the finite seed. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed

theorem eventually_seed_trial_mach_schedule
    {Xmin τ₀ μ₀ ε L Rm D freqFloor : ℝ}
    (hx : 2 ≤ Xmin) (hτ : 0 < τ₀) (hm : 0 < μ₀)
    (hL : 1 ≤ L) (hRm : 0 < Rm) (hD : 0 ≤ D) (time : 1506 < Rm*L)
    (N q k j : ℕ) (room : (q*2+3:ℕ) < L) (stateCost : (k:ℝ) ≤ L)
    (residualCost : (j:ℝ) ≤ ((N:ℝ)-1-Rm)*L) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let freq := X^L
      let τ := 6*X^(-(498:ℝ))
      let G := 1+(1+Rm)*Real.log freq
      0 < μ ∧ μ ≤ min 1 μ₀ ∧ 0 < τ ∧ τ ≤ τ₀ ∧ Xmin ≤ X ∧ X ≤ freq ∧ max 48 freqFloor ≤ freq ∧
      μ = freq^(-Rm) ∧ 1 ≤ τ/μ ∧ 1 ≤ G ∧ Real.log freq ≤ G ∧ 4/ε ≤ Real.exp G ∧
      G ≤ 2*(1+Rm)*Real.log freq ∧ X^k ≤ freq ∧ X^j*((freq⁻¹)^N*freq) ≤ μ ∧
      ((Finset.Icc 3 N).card:ℝ)*X^(q*2+3) ≤ freq ∧ 6*D*(2*X^(q*2+3)+1) ≤ freq := by
  have hLp := zero_lt_one.trans_le hL
  obtain ⟨ramp,ramp0,rampμ,ramp1,parameters⟩ := exists_seedMachRange hx hτ hm hLp hRm
  have eventuallyRamp : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ ramp :=
    eventually_nhdsWithin_of_eventually_nhds (mem_of_superset (Iio_mem_nhds ramp0) Iio_subset_Iic_self)
  have grow := tendsto_rpow_neg_nhdsGT_zero
    (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) (mul_pos hRm hLp))
  let s := q*2+3
  let cnt := ((Finset.Icc 3 N).card:ℝ)
  have freqGrow := (tendsto_rpow_atTop hLp).comp grow
  have remain := (tendsto_rpow_atTop (sub_pos.mpr room)).comp grow
  filter_upwards [self_mem_nhdsWithin,eventuallyRamp,
    freqGrow.eventually (eventually_ge_atTop (max (max 48 freqFloor) (max (Real.exp 1) (4/ε)))),
    remain.eventually (eventually_ge_atTop (max cnt (18*D)))] with μ hμ hSmall hFreq hRest
  intro X freq τ G
  have μp : 0 < μ := hμ
  obtain ⟨hX,hf,ht,ht0,_,_,_,hMach,_,_⟩ := parameters μ μp hSmall
  have x1 : 1 ≤ X := one_le_two.trans (hx.trans hX)
  have xp : 0 < X := zero_lt_one.trans_le x1
  have fp : 0 < freq := zero_lt_one.trans_le hf
  have unit : μ ≤ min 1 μ₀ := le_min
    ((hSmall.trans ramp1).trans (by norm_num)) (hSmall.trans rampμ)
  have tf : 1 ≤ τ/μ := (by norm_num : (1:ℝ) ≤ 6).trans
    (seed_time_ge_six_at_mach x1 μp (by linarith only [time]) (show freq = X^L from rfl) hMach.symm)
  have xf : X ≤ freq := (Real.rpow_one X).symm.le.trans (Real.rpow_le_rpow_of_exponent_le x1 hL)
  have lf : 1 ≤ Real.log freq := (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans ((le_max_right _ _).trans hFreq)))
  have prod : 0 ≤ Rm*Real.log freq := mul_nonneg hRm.le (zero_le_one.trans lf)
  have lg : Real.log freq ≤ G := by dsimp only [G]; linarith only [prod]
  have g1 : 1 ≤ G := lf.trans lg
  have eg : 4/ε ≤ Real.exp G := ((le_max_right _ _).trans ((le_max_right _ _).trans hFreq)).trans
    ((Real.exp_log fp).symm.le.trans (Real.exp_le_exp.mpr lg))
  have gu : G ≤ 2*(1+Rm)*Real.log freq := by dsimp only [G]; linarith only [lf,prod]
  have stateGate : X^k ≤ freq := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le x1 stateCost
  have residualGate := seed_residual_frequency_payment_at_mach x1 hf (show freq = X^L from rfl)
    hMach.symm residualCost
  have divide : X^(L-(s:ℝ)) = freq/X^s := by
    rw [Real.rpow_sub xp,Real.rpow_natCast]
  have hRest' : max cnt (18*D) ≤ X^(L-(s:ℝ)) := hRest
  have total : max cnt (18*D)*X^s ≤ freq :=
    (le_div_iff₀ (pow_pos xp _)).mp (hRest'.trans_eq divide)
  have tailGate : cnt*X^s ≤ freq :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg xp.le _)).trans total
  have headGate : 6*D*(2*X^s+1) ≤ freq := calc
    _ ≤ (18*D)*X^s := by
      have pow := one_le_pow₀ (n := s) x1
      have bound : 2*X^s+1 ≤ 3*X^s := by linarith only [pow]
      exact (mul_le_mul_of_nonneg_left bound (mul_nonneg (by norm_num) hD)).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg xp.le _)).trans total
  exact ⟨μp,unit,ht,ht0,hX,xf,(le_max_left _ _).trans hFreq,hMach.symm,tf,g1,lg,eg,
    gu,stateGate,residualGate,tailGate,headGate⟩

end ChaplyginBlowup.Seed
