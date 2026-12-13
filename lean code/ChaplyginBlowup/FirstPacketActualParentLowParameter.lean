import ChaplyginBlowup.OuterSeedActualFirstRay
import ChaplyginBlowup.SeedParticleFlowOnNewtonState

/-! Read the low parent parameter from the actual selected seed's
Mach bound and closed weighted state, on that seed's first time window. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic

/-- The same exact parent's velocity and spatial Jacobian fit a single
parameter fixed by its original state constants. -/
theorem first_packet_parent_low_parameter_of_seed_state
    {T Tseed μ Kstate Cweighted G R : ℝ} {f : Flow}
    (hKstate : 0 ≤ Kstate) (hWeighted : 0 ≤ Cweighted) (hG : 1 ≤ G)
    (hμ : μ ≤ 1) (hWindow : T ≤ Tseed)
    (state : SeedMachStateBound Tseed μ Kstate f)
    (weighted : WeightedSeedStateClass f T (5/4) R (Cweighted*G)) :
    let Pparent := Real.exp ((1+Kstate+Cweighted)*G)
    2 ≤ Pparent ∧ Real.log Pparent = (1+Kstate+Cweighted)*G ∧
      ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
        ‖f.v w.1 w.2‖ ≤ Pparent ∧
        ‖velocityJacobian (Function.uncurry f.v) w‖ ≤ Pparent := by
  obtain ⟨J,hJ,hLogJ,jac⟩ := weighted.velocity_jacobian (by norm_num)
  have hBase : 1 ≤ 1+Kstate+Cweighted := by linarith only [hKstate,hWeighted]
  have hExponent : 1 ≤ (1+Kstate+Cweighted)*G := one_le_mul_of_one_le_of_one_le hBase hG
  refine ⟨by linarith only [hExponent,Real.add_one_le_exp ((1+Kstate+Cweighted)*G)],Real.log_exp _,?_⟩
  intro w hw
  have velocity : ‖f.v w.1 w.2‖ ≤ Kstate :=
    (state ⟨w.1,⟨hw.1.1,hw.1.2.trans hWindow⟩⟩ w.2).1.trans
      (mul_le_of_le_one_right hKstate hμ)
  exact ⟨velocity.trans (by
    linarith only [hWeighted,le_mul_of_one_le_right (zero_le_one.trans hBase) hG,
      Real.add_one_le_exp ((1+Kstate+Cweighted)*G)]),
    (jac ⟨w.1,hw.1⟩ w.2).trans ((Real.log_le_iff_le_exp (zero_lt_one.trans_le hJ)).mp
      (hLogJ.trans (mul_le_mul_of_nonneg_right
        (by linarith only [hKstate] : Cweighted ≤ 1+Kstate+Cweighted) (zero_le_one.trans hG))))⟩

/-- The original seed logarithmic scale is bounded before any first
packet order is selected. -/
theorem first_packet_logarithmic_scale_le {Rm L X z : ℝ}
    (hRm : 0 ≤ Rm) (hL : 0 ≤ L) (hz : 1 ≤ z) (hX : z^4 = X) :
    1+(1+Rm)*Real.log (X^L) ≤ (1+4*(1+Rm)*L)*z := by
  have hXpos : 0 < X := hX ▸ pow_pos (zero_lt_one.trans_le hz) 4
  have hLogX : Real.log X ≤ 4*z := by
    rw [← hX,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hz)]
  rw [Real.log_rpow hXpos]
  nlinarith only [hz,mul_le_mul_of_nonneg_left hLogX
    (mul_nonneg (show 0 ≤ 1+Rm by linarith only [hRm]) hL)]

end ChaplyginBlowup.Seed
