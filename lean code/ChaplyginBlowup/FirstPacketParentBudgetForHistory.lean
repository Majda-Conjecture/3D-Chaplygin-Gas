import ChaplyginBlowup.FirstPacketParentInverseBudget

/-! Recover the parent budget from a specified seed on its actual first
packet window. Its exponent is chosen before the Mach number, allowing the
same completed finite sum to be read at a sharper signed tolerance. -/

noncomputable section
open Filter Set
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem exists_first_packet_parent_inverse_budget_on_seed_state
    (bLin : ℕ) {Rm L Cw Cf Kstate : ℝ} (hRm : 0 < Rm) (hL : 1 ≤ L)
    (hCw : 0 ≤ Cw) (hCf : 0 ≤ Cf) (hK : 0 < Kstate) :
    ∃ D C₁ : ℝ, 0 ≤ D ∧ 0 < C₁ ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let T := (outerSlowWidth z 0+6*outerSlowWidth z 1)/μ
      let Tseed := 6*X^(-(498:ℝ))/μ
      let G := 1+(1+Rm)*Real.log (X^L)
      ∀ {R : ℝ} {b : ℕ} {f : Flow}, 0 < T → T ≤ Tseed →
        SeedMachStateBound Tseed μ Kstate f →
        FirstOuterSeedState true T Tseed (X^L) R G b f (Cw*G) →
        FirstOuterSeedParentInverseBudget bLin f T G Cw Cf 0 C₁ (Real.exp (D*G)) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,inverse⟩ := exists_first_packet_actual_parent_inverse_inputs bLin
  let M := 1+max 0 Helmholtz.massEstimateConstant
  let D := 510+Cw+Cf+C₀*(1+Cw)+Real.log M
  have hM : 1 ≤ M := le_add_of_nonneg_right (le_max_left _ _)
  have hD : 0 ≤ D := by dsimp only [D]; positivity [Real.log_nonneg hM,zero_le_one.trans hC₀]
  refine ⟨D,C₁,hD,hC₁,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min zero_lt_one (inv_pos.mpr hK))] with μ small
  intro X z T Tseed G R b f hT window bounds state
  have hSpeed : Kstate*μ ≤ 1 := (mul_le_mul_of_nonneg_left (small.2.trans (min_le_right _ _)) hK.le).trans_eq
    (mul_inv_cancel₀ hK.ne')
  obtain ⟨Bg,weak,rep,cPath,vPath,caps⟩ := inverse small.1 (small.2.trans (min_le_left _ _)) hRm hL hCw hCf
    (by norm_num : (0:ℝ) ≤ 0) hSpeed hT window bounds state
  refine ⟨hT,Bg,weak,rep,cPath,vPath,?_⟩
  intro v same
  obtain ⟨H,r,A,hH,hr,hA,hCost,orders,low⟩ := caps v same
  exact ⟨H,r,A,hH,hr,hA,hCost,orders,low (P := Real.exp (D*G)) le_rfl⟩

end ChaplyginBlowup.Seed
