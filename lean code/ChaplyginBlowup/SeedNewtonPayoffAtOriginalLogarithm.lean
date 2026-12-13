import ChaplyginBlowup.OuterSeedFrequencyCost

/-! At the seed parameters already selected, the logarithm in the
physical Newton theorem is exactly 1 + log λ + log μ⁻¹. Pay the
truncation and the radial correction at this very frequency. -/
noncomputable section
namespace ChaplyginBlowup.Seed

theorem newton_payoff_at_original_logarithm {X L Rm μ Cq d R : ℝ}
    (hx : 2 ≤ X) (hl : 1 ≤ L) (hr : 1 ≤ Rm) (hc : 0 ≤ Cq) (hd : 0 ≤ d)
    (hm : μ = (X^L)^(-Rm)) (radius : R ≤ (X^L)^(d*(1+Rm))) :
    let freq := X^L
    let G := 1+Real.log freq+Real.log μ⁻¹
    let N := ⌊(2*Cq+d+2)*(1+Rm)+2⌋₊+1
    G = 1+(1+Rm)*Real.log freq ∧ 1 ≤ G ∧ Real.log freq ≤ G ∧
    G ≤ 2*(1+Rm)*Real.log freq ∧ Cq*G ≤ (N:ℝ)*Real.log freq ∧
    R*Real.exp (-((N:ℝ)*Real.log freq)+Cq*G) ≤ μ^2*freq⁻¹ := by
  intro freq G N
  have x₁ := one_le_two.trans hx
  have xfreq : X ≤ freq := (Real.rpow_one X).symm.le.trans (Real.rpow_le_rpow_of_exponent_le x₁ hl)
  have hf := x₁.trans xfreq
  have fp := zero_lt_one.trans_le hf
  have hlog := Real.log_nonneg hf
  have logHalf : (1:ℝ)/2 ≤ Real.log freq := by
    have atTwo := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
    norm_num at atTwo
    exact atTwo.trans (Real.log_le_log zero_lt_two (hx.trans xfreq))
  have sum : 1 ≤ (1+Rm)*Real.log freq := calc
    (1:ℝ) = 2*(1/2:ℝ) := by norm_num
    _ ≤ _ := mul_le_mul (by linarith only [hr]) logHalf (by norm_num) (by linarith only [hr])
  have rpos := zero_le_one.trans hr
  have order : (2*Cq+d+2)*(1+Rm)+2 < (N:ℝ) := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((2*Cq+d+2)*(1+Rm)+2)
  have eq : G = 1+(1+Rm)*Real.log freq := by
    change 1+Real.log freq+Real.log μ⁻¹ = _
    rw [Real.log_inv,show μ = freq^(-Rm) from hm,Real.log_rpow fp]
    ring
  have cap : G ≤ 2*(1+Rm)*Real.log freq := by rw [eq]; linarith only [sum]
  have count : Cq*(2*(1+Rm)) ≤ (N:ℝ) := by
    have off := mul_nonneg (add_nonneg hd (by norm_num : (0:ℝ) ≤ 2)) (add_nonneg zero_le_one rpos)
    linarith only [order,off]
  refine ⟨eq,by rw [eq]; linarith only [sum],?_,cap,?_,
    outer_seed_weighted_correction_at_mach hf hm hc cap radius order⟩
  · rw [eq]; linarith only [mul_nonneg rpos hlog]
  · exact (mul_le_mul_of_nonneg_left cap hc).trans
      ((mul_assoc Cq (2*(1+Rm)) _).ge.trans (mul_le_mul_of_nonneg_right count hlog))

end ChaplyginBlowup.Seed
