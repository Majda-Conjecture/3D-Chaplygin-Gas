import ChaplyginBlowup.SpatialFriedrichs
import ChaplyginBlowup.TimeStrongMultiplication

/-! The derivative of the actual spatial flux commutator goes to zero
strongly in the Bochner slab, with time-dependent coefficients. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 1500000 in
/-- The two differentiations of the smoothed fields and the derivative of
the unsmoothed coefficient are kept in the derivative of the flux error. -/
theorem spatialMollificationError_derivative_timeL2_zero {T : ℝ}
    (A : ℝ → Space → K →L[ℝ] K)
    (hA : ∀ t, MemLp (A t) ∞ (volume : Measure Space))
    (hA₁ : ∀ t, ContDiff ℝ 1 (A t)) {D : ℝ} (hD : 0 ≤ D)
    (hAD : ∀ t x, ‖fderiv ℝ (A t) x‖ ≤ D)
    (e : Space) (u : TimeL2 T L²) :
    let M t := spatialCoefficientL2 (hA t)
    let Me t := spatialCoefficientL2 (memLp_spatialCoefficientDerivative (hA₁ t) (hAD t) e)
    let J (n : ℕ) := spatialMollifier (K := K) n
    let Jd (n : ℕ) := spatialMollifierDerivative (K := K) n e
    let W (n : ℕ) (t : ℝ) := (Jd n).comp (M t) - (M t).comp (Jd n) - (Me t).comp (J n)
    ContinuousOn M (Icc 0 T) → ContinuousOn Me (Icc 0 T) →
    ∃ hW : ∀ n, MemLp (W n) ∞ (timeMeasure T),
      (∀ n, ∀ᵐ t ∂timeMeasure T,
        IsSpatialWeakDerivative e (J n (M t (u t)) - M t (J n (u t)))
          (boundedL2Multiplier (hW n) u t)) ∧
      Tendsto (fun n => boundedL2Multiplier (hW n) u) atTop (𝓝 0) := by
  intro M Me J Jd W hMc hMec
  have hWc (n : ℕ) : ContinuousOn (W n) (Icc 0 T) := by
    exact ((continuousOn_const.clm_comp hMc).sub (hMc.clm_comp continuousOn_const)).sub
      (hMec.clm_comp continuousOn_const)
  let hW (n : ℕ) : MemLp (W n) ∞ (timeMeasure T) :=
    memLp_top_of_timeContinuousOn (T := T) (E := L² →L[ℝ] L²) (f := W n) (hWc n)
  refine ⟨hW,?_,?_⟩
  · intro n
    filter_upwards [boundedL2Multiplier_ae (hW n) u] with t ht
    rw [ht]
    simp only [W,sub_apply,comp_apply]
    exact (spatialMollificationError_weakDerivative_and_tendsto_zero
      (hA t) (hA₁ t) hD (hAD t) e (u t)).1 n
  · obtain ⟨C,_,hC⟩ := exists_spatialFriedrichsError_bound (K := K) e
    have hMe (t : ℝ) : ‖Me t‖ ≤ D * ‖e‖ := by
      apply spatialCoefficientL2_norm_le _ (mul_nonneg hD (norm_nonneg e))
      exact Eventually.of_forall fun x => ((fderiv ℝ (A t) x).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hAD t x) (norm_nonneg e))
    have hBound (n : ℕ) : ∀ᵐ t ∂timeMeasure T, ‖W n t‖ ≤ C * D + 2 * (D * ‖e‖) := by
      apply Eventually.of_forall
      intro t
      have hW' : W n t = spatialFriedrichsError n e (M t) (Me t) +
          ((J n).comp (Me t) - (Me t).comp (J n)) := by
        apply ContinuousLinearMap.ext
        intro x
        change Jd n (M t x) - M t (Jd n x) - Me t (J n x) =
          Jd n (M t x) - M t (Jd n x) - J n (Me t x) + (J n (Me t x) - Me t (J n x))
        abel
      have hJ : ‖J n‖ ≤ 1 := spatialMollifier_norm_le n
      have hL : ‖(J n).comp (Me t)‖ ≤ D * ‖e‖ :=
        ((J n).opNorm_comp_le (Me t)).trans ((mul_le_mul_of_nonneg_right hJ (norm_nonneg _)).trans
          (by simpa only [one_mul] using hMe t))
      have hR : ‖(Me t).comp (J n)‖ ≤ D * ‖e‖ :=
        ((Me t).opNorm_comp_le (J n)).trans ((mul_le_mul_of_nonneg_left hJ (norm_nonneg _)).trans
          (by simpa only [mul_one] using hMe t))
      have hF : ‖spatialFriedrichsError n e (M t) (Me t)‖ ≤ C * D :=
        hC (A t) (hA t) (hA₁ t) D hD (hAD t) n
      have hRest : ‖(J n).comp (Me t) - (Me t).comp (J n)‖ ≤ 2 * (D * ‖e‖) := by
        rw [two_mul]
        exact (norm_sub_le ((J n).comp (Me t)) ((Me t).comp (J n))).trans (add_le_add hL hR)
      calc
        ‖W n t‖ = ‖spatialFriedrichsError n e (M t) (Me t) +
            ((J n).comp (Me t) - (Me t).comp (J n))‖ := congrArg norm hW'
        _ ≤ ‖spatialFriedrichsError n e (M t) (Me t)‖ +
            ‖(J n).comp (Me t) - (Me t).comp (J n)‖ :=
          norm_add_le (spatialFriedrichsError n e (M t) (Me t)) ((J n).comp (Me t) - (Me t).comp (J n))
        _ ≤ _ := add_le_add hF hRest
    have hLim : ∀ᵐ t ∂timeMeasure T, ∀ z : L², Tendsto (fun n => W n t z) atTop (𝓝 0) := by
      apply Eventually.of_forall
      intro t z
      simpa only [W,sub_apply,comp_apply] using
        (spatialMollificationError_weakDerivative_and_tendsto_zero (hA t) (hA₁ t) hD (hAD t) e z).2
    obtain ⟨v,hv,hlim⟩ := exists_timeL2_limit_of_bounded_operator_action W hW hBound
      (fun _ => 0) (hLim.mono fun _ h z => by simpa only [zero_apply] using h z) u
    have he : v = 0 := by
      apply Lp.ext
      filter_upwards [hv,Lp.coeFn_zero L² 2 (timeMeasure T)] with t ht hz
      simpa only [zero_apply,hz,Pi.zero_apply] using ht
    rwa [he] at hlim

end ChaplyginBlowup
