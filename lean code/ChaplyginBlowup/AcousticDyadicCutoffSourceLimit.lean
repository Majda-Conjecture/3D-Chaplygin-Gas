import ChaplyginBlowup.SobolevCutoffLimit
import Mathlib.Data.Nat.Choose.Bounds

/-! Real source truncation on the dyadic radii of the manuscript. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Dyadic Helmholtz

/-- The actual pressure and gradient truncation error tends to zero in the
same original ordinary or annular source norm along dyadic radii. -/
theorem Variables.Sobolev.spatialCut_source_convergence_dyadic {τ : Measure ℝ} [SFinite τ]
    {U : Variables ℝ} (hU : U.Sobolev τ) :
    (ordinaryNorm τ U.kinetic ≠ ⊤ → Tendsto (fun n : ℕ => ordinaryNorm τ (U.cutError ((2:ℝ)^n))) atTop (𝓝 0)) ∧
    (sourceNorm τ U.kinetic ≠ ⊤ → Tendsto (fun n : ℕ => sourceNorm τ (U.cutError ((2:ℝ)^n))) atTop (𝓝 0)) := by
  obtain ⟨K,hK,hB⟩ := Variables.cutError_bound
  let D := K • U.size
  have hb (n : ℕ) : ∀ᵐ z ∂τ.prod volume, ‖U.cutError ((2:ℝ)^n) z‖ ≤ ‖D z‖ :=
    Eventually.of_forall fun z => by
      change ‖U.cutError ((2:ℝ)^n) z‖ ≤ ‖K*U.size z‖
      rw [Real.norm_of_nonneg (show 0 ≤ K*U.size z from mul_nonneg hK.le (Real.sqrt_nonneg _))]
      exact hB U _ (by positivity) z
  constructor
  · intro hF
    have hD : ordinaryNorm τ D ≠ ⊤ := by
      change ordinaryNorm τ (K • U.size) ≠ ⊤
      unfold ordinaryNorm
      have hMul (t : ℝ) : eLpNorm (fun x => (K • U.size) (t,x)) 2 (volume : Measure Space) =
          ‖K‖ₑ*eLpNorm (fun x => U.size (t,x)) 2 volume :=
        eLpNorm_const_smul K (fun x => U.size (t,x)) 2 volume
      simp_rw [hMul]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      exact ENNReal.mul_ne_top enorm_ne_top
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (3:ℝ≥0∞) ≠ ⊤) hF) hU.ordinary_bound)
    apply ordinary_vanish_dominated (fun n => Variables.cutError_meas hU _) (hU.size_meas.const_smul K) hD hb
    exact Eventually.of_forall fun z => by
      have hr : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      filter_upwards [hr.eventually_gt_atTop ‖z.2‖] with n hn
      exact Variables.cutError_inner (by positivity) U z hn
  · intro hF
    have hD : sourceNorm τ D ≠ ⊤ := by
      change sourceNorm τ (K • U.size) ≠ ⊤
      simp only [sourceNorm,shellL2,eLpNorm_const_smul,← mul_left_comm ‖K‖ₑ,ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top enorm_ne_top
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (9:ℝ≥0∞) ≠ ⊤) hF) hU.weighted_bound)
    apply dyadic_vanish_outside hD hb
    intro n
    have hn : (n:ℝ)+1 ≤ (2:ℝ)^n := by
      exact_mod_cast (show n+1 ≤ 2^n from by simpa using Nat.choose_succ_le_two_pow n 1)
    exact Eventually.of_forall fun z hz => Variables.cutError_inner (by positivity) U z (hz.trans_le hn)

end ChaplyginBlowup.Acoustic
