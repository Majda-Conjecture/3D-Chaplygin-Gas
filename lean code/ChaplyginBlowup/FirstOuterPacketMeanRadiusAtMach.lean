import ChaplyginBlowup.OuterPacketQuarterFrequencyBudget
import ChaplyginBlowup.PreparedPacketMeanRadiusAtFrequency

/-! The incoming weight of the exact seed and the first mean inverse fit
beneath the first packet's quarter frequency after the fixed Mach selection. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 7000000 in
theorem eventually_first_packet_mean_radius_at_mach
    {Rm L C ε : ℝ} (hRm : 0 < Rm) (hL : 1 ≤ L) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ C ≤ D ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let G := 1+(1+Rm)*Real.log (X^L)
      let Rprev := μ⁻¹*X^(9034:ℕ)
      let P := Real.exp (D*G)
      let P₀ := P^2
      let Rmean := max Rprev (P^45)
      let freq := outerLayerFrequency z 0
      let Y := Real.exp (z^(3/2:ℝ)/4)
      2 ≤ P ∧ Real.exp (C*G) ≤ P ∧ 1 ≤ Rprev ∧
      Rprev ≤ Rmean ∧ P^45 ≤ Rmean ∧ Rprev ≤ P₀^39 ∧ Rmean ≤ P₀^39 ∧
      P₀^276 ≤ Y ∧ Y^4 = freq ∧ 12/freq ≤ ε ∧ 8/Y ≤ ε := by
  let D := max C 9035
  have hD : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 9035).trans (le_max_right _ _)
  have hDC : C ≤ D := le_max_left _ _
  let A := 1+4*(1+Rm)*L
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨z₀,hz₀,quarter⟩ := exists_outer_packet_quarter_frequency_budget (552*D*A) ε hε
  let X (μ : ℝ) := μ^(-1/(Rm*L))
  have hL₀ := zero_lt_one.trans_le hL
  have hDμ : 0 < Rm*L := mul_pos hRm hL₀
  have grow : Tendsto X (𝓝[>] (0:ℝ)) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num) hDμ)
  have hlarge := grow.eventually (eventually_ge_atTop (z₀^4))
  have positive : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ := self_mem_nhdsWithin
  refine ⟨D,hD,hDC,?_⟩
  filter_upwards [hlarge,positive] with μ large hμ
  intro x z G Rprev P P₀ Rmean freq Y
  have hX : 1 ≤ x := (one_le_pow₀ (one_le_two.trans hz₀) : 1 ≤ z₀^4).trans large
  have hx := zero_lt_one.trans_le hX
  have hz : 1 ≤ z := Real.one_le_rpow hX (by norm_num)
  have frame : z^4 = x := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
    norm_num
  have zlarge : z₀ ≤ z := by
    by_contra! h
    have hP : z₀^4 ≤ z^4 := by rw [frame]; exact large
    exact (not_lt_of_ge hP) (pow_lt_pow_left₀ h (zero_le_one.trans hz) (by decide : (4:ℕ) ≠ 0))
  have hLogX := Real.log_nonneg hX
  have hLogF : Real.log x ≤ Real.log (x^L) := by
    rw [Real.log_rpow hx]
    exact le_mul_of_one_le_left hLogX hL
  have hF₀ : 0 ≤ Real.log (x^L) := hLogX.trans hLogF
  have hG : 1 ≤ G := le_add_of_nonneg_right (mul_nonneg (by positivity) hF₀)
  have hLogG : Real.log x ≤ G := hLogF.trans (by
    dsimp only [G]
    linarith only [mul_nonneg hRm.le hF₀])
  have hGz : G ≤ A*z := by
    have logz := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hz)
    have hl : Real.log x ≤ 4*z := by
      rw [← frame,Real.log_pow]
      push_cast
      linarith only [logz]
    have p := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1+Rm)*L)
    dsimp only [G,A]
    rw [Real.log_rpow hx]
    nlinarith only [p,hz]
  have machInv : μ⁻¹ = (x^L)^Rm := by
    dsimp only [x]
    rw [← Real.rpow_mul (Real.rpow_nonneg hμ.le _) L Rm,← Real.rpow_mul hμ.le]
    rw [show (-1/(Rm*L))*(L*Rm) = (-1:ℝ) from by field_simp [hRm.ne',hL₀.ne'] <;> ring,
      Real.rpow_neg_one]
  have hInv₁ : 1 ≤ μ⁻¹ := by
    rw [machInv]
    exact Real.one_le_rpow (Real.one_le_rpow hX hL₀.le) hRm.le
  have hRprev : 1 ≤ Rprev := one_le_mul_of_one_le_of_one_le hInv₁ (one_le_pow₀ hX)
  have hRpay : Real.log Rprev ≤ 9035*G := by
    dsimp only [Rprev]
    rw [Real.log_mul (inv_ne_zero hμ.ne') (pow_ne_zero _ hx.ne'),machInv,
      Real.log_rpow (Real.rpow_pos_of_pos hx _),Real.log_pow]
    push_cast
    have hg : Rm*Real.log (x^L) ≤ G := by dsimp only [G]; linarith only [hF₀]
    linarith only [hg,hLogG]
  have hp : 2 ≤ P := by
    have hf : (2:ℝ) ≤ Real.exp 1 := by
      linarith only [Real.add_one_le_exp (1:ℝ)]
    exact hf.trans (Real.exp_le_exp.mpr (one_le_mul_of_one_le_of_one_le hD hG))
  have cmp : Real.exp (C*G) ≤ P :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hDC (zero_le_one.trans hG))
  have hPrev : Rprev ≤ P^45 := calc
    _ ≤ Real.exp (9035*G) := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hRprev)).mp hRpay
    _ ≤ P := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right C 9035) (zero_le_one.trans hG))
    _ ≤ P^45 := by
      simpa only [pow_one] using pow_le_pow_right₀ (one_le_two.trans hp) (by decide : 1 ≤ 45)
  obtain ⟨_,hFreq,pay,δ₁,δ₂⟩ := quarter z zlarge 0
  change Real.exp (552*D*A*z) ≤ Y at pay
  have payP : P^552 ≤ Y := by
    dsimp only [P]
    rw [← Real.exp_nat_mul]
    apply (Real.exp_le_exp.mpr _).trans pay
    have p := mul_le_mul_of_nonneg_left hGz (by positivity : 0 ≤ 552*D)
    push_cast
    nlinarith only [p]
  obtain ⟨_,_,_,prev,win,old,mean,hY⟩ := preparedPacket_mean_radius_budget hp hRprev hPrev payP
  exact ⟨hp,cmp,hRprev,prev,win,old,mean,hY,hFreq,δ₁,δ₂⟩

end ChaplyginBlowup.Seed
