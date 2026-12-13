import ChaplyginBlowup.OuterSeedFrequencyCost

/-! Select the finite seed parameters first and pay the correction at the
specified physical frequency for every sufficiently small Mach number. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem eventually_seed_correction_at_chosen_scales {s η Cq d : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) (hCq : 0 ≤ Cq) (hd : 0 ≤ d)
    (q : ℕ) (cost : ℕ → ℝ) :
    let Rm := s+11+s/η
    ∃ (N : ℕ) (L D : ℝ), 2 ≤ N ∧ 0 < L ∧ 10*(cost N+q+100) < L ∧
      D = Rm*L ∧ 1506 < D ∧ s/Rm < η/(1+η) ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/D)
        let freq := X^L
        let G := 1+(1+Rm)*L*Real.log X
        2 ≤ X ∧ 1 ≤ freq ∧ freq = μ^(-1/Rm) ∧ μ = freq^(-Rm) ∧
        1 ≤ G ∧ Real.log freq ≤ G ∧ Cq*G ≤ (N:ℝ)*Real.log freq ∧
        ∀ Rwt ≤ freq^(d*(1+Rm)), Rwt*Real.exp (-((N:ℝ)*Real.log freq)+Cq*G) ≤ μ^2*freq⁻¹ := by
  intro Rm
  obtain ⟨hr,ratio,N,gap,L,D,hL,hCost,hD,hDlarge⟩ := exists_seedFrequencyParameters hs hη q Cq d cost
  change D = Rm*L at hD
  change s+10 < Rm at hr
  change (2*Cq+d+2)*(1+Rm)+2 < (N:ℝ) at gap
  have hRm : 0 < Rm := by linarith only [hr,hs]
  have dp : 0 < D := by linarith only [hDlarge]
  have pay := mul_nonneg (add_nonneg hd (by norm_num : (0:ℝ) ≤ 2)) (add_nonneg zero_le_one hRm.le)
  have Cpos := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCq) (add_nonneg zero_le_one hRm.le)
  have nlarge : (2:ℝ) ≤ (N:ℝ) := by linarith only [gap,pay,Cpos]
  have nCost : Cq*(2*(1+Rm)) ≤ (N:ℝ) := by linarith only [gap,pay]
  refine ⟨N,L,D,by exact_mod_cast nlarge,hL,hCost,hD,hDlarge,ratio,?_⟩
  have hX := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) dp)
  have hf := (tendsto_rpow_atTop hL).comp hX
  filter_upwards [self_mem_nhdsWithin,hX.eventually (eventually_ge_atTop 2),
    hf.eventually (eventually_ge_atTop (Real.exp 1))] with μ hμ hx hf₀
  intro X freq G
  have hμp : 0 < μ := hμ
  have hXp : 0 < X := zero_lt_two.trans_le hx
  have hlog : 1 ≤ Real.log freq := (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos _) hf₀)
  have hOne : 1 ≤ freq := Real.one_le_rpow (one_le_two.trans hx) hL.le
  have ex : (-1/D)*L = -1/Rm := by rw [hD]; field_simp [hRm.ne',hL.ne']
  have rel : freq = μ^(-1/Rm) := by change (μ^(-1/D))^L = _; rw [← Real.rpow_mul hμp.le,ex]
  have back : μ = freq^(-Rm) := by
    rw [rel,← Real.rpow_mul hμp.le,show (-1/Rm)*(-Rm) = 1 by field_simp [hRm.ne'],Real.rpow_one]
  have logEq : Real.log freq = L*Real.log X := Real.log_rpow hXp L
  have gf : G = 1+(1+Rm)*Real.log freq := by dsimp only [G]; rw [logEq]; ring
  have hlog₀ := zero_le_one.trans hlog
  have add := mul_nonneg hRm.le hlog₀
  have gg : G ≤ 2*(1+Rm)*Real.log freq := by rw [gf]; linarith only [hlog,add]
  refine ⟨hx,hOne,rel,back,?_,?_,?_,?_⟩
  · rw [gf]; exact le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one hRm.le) hlog₀)
  · rw [gf]; linarith only [add]
  · exact (mul_le_mul_of_nonneg_left gg hCq).trans
      ((mul_assoc Cq (2*(1+Rm)) _).ge.trans (mul_le_mul_of_nonneg_right nCost hlog₀))
  · intro Rwt hRad
    exact outer_seed_weighted_correction_at_mach hOne back hCq gg hRad gap

end ChaplyginBlowup.Seed
