import ChaplyginBlowup.FirstPacketActualParentLowParameter
import ChaplyginBlowup.OuterSeedFirstRaySchedule

/-! On every spatial label the original seed's common logarithmic
derivative cost, including the slow-time Mach factor, fits the next shear. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem eventually_first_parent_gradient_below_new_shear
    {Rm L : ℝ} (hRm : 0 < Rm) (hL : 1 ≤ L) (Cw : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let G := 1+(1+Rm)*Real.log (X^L)
      ∀ {T R : ℝ} {f : Flow}, WeightedSeedStateClass f T (5/4) R (Cw*G) →
        ∀ (t : Icc (0:ℝ) T) (x : Space),
          ‖μ⁻¹ • velocityJacobian (Function.uncurry f.v) (t,x)‖ ≤ outerShearSize z 1 := by
  let M := Rm*L
  let d := M+Cw*((1+Rm)*L)
  have hM : 0 < M := mul_pos hRm (zero_lt_one.trans_le hL)
  have small : Tendsto (fun X : ℝ => Real.exp Cw*(X^d*Real.exp (-(X^(1/4:ℝ))))) atTop (𝓝 0) := by
    simpa only [neg_one_mul,mul_zero] using
      (stretched_exponential_dominates_power (by norm_num : (0:ℝ) < 1/4) (zero_lt_one : (0:ℝ) < 1) d).const_mul (Real.exp Cw)
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hM)
  filter_upwards [grow.eventually (small.eventually_lt_const zero_lt_one),self_mem_nhdsWithin] with μ price hμ
  intro X z G T R f weighted t x
  have positive : 0 < μ := hμ
  have hX : 0 < X := Real.rpow_pos_of_pos positive _
  have muLog : M*Real.log X = -Real.log μ := by
    change M*Real.log (μ^(-1/M)) = _
    rw [Real.log_rpow positive]
    field_simp [hM.ne']
  have repr : μ⁻¹*Real.exp (Cw*G) = Real.exp Cw*X^d := by
    rw [← Real.exp_log (inv_pos.mpr positive),← Real.exp_add,Real.rpow_def_of_pos hX,← Real.exp_add]
    congr 1
    rw [Real.log_inv,← muLog]
    dsimp only [G,d]
    rw [Real.log_rpow hX]
    ring
  have ratio : (Real.exp Cw*X^d)/Real.exp z < 1 := by
    simpa only [div_eq_mul_inv,← Real.exp_neg,mul_assoc,z,X] using price
  obtain ⟨J,hJ,budget,caps⟩ := weighted.velocity_jacobian (by norm_num)
  have cap := (caps t x).trans ((Real.log_le_iff_le_exp (zero_lt_one.trans_le hJ)).mp budget)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr positive.le)]
  exact (mul_le_mul_of_nonneg_left cap (inv_nonneg.mpr positive.le)).trans
    (repr.le.trans ((div_lt_one (Real.exp_pos _)).mp ratio).le)

end ChaplyginBlowup.Seed
