import ChaplyginBlowup.WeightedFlowMeasure
import ChaplyginBlowup.CompleteParticleFlowVariation
import ChaplyginBlowup.OpenAIGeometry.LpParameterIntegral

/-! Integrate the actual composed velocity derivatives, as in OpenAI's
BaseEulerFlowL2.lean, with a transported weight and two free times.
This gives finite weighted norms before the sharper absorption step. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Interval

namespace ChaplyginBlowup.Acoustic

open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 13500000 in
theorem completeParticleFlow_weightedDisplacementJet_memLp {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x)))
    {V : Space → Space} (hV : ContDiff ℝ ∞ V)
    (s t : Icc (0:ℝ) T) (hInv : ∀ x, P (V x) s = x)
    (μ : Measure Space) [SFinite μ] {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (n : ℕ) (M : ℕ → ℝ) (hM : ∀ i, 0 ≤ M i) :
    let I := Icc (0:ℝ) T
    let Y (r : ℝ) (x : Space) := traceExtension hT (P (V x)) r
    let b (r : ℝ) := A.field (projIcc 0 T hT r)
    (∀ r ∈ I, μ.map (Y r) ≤ ENNReal.ofReal C • μ) →
    (∀ i, 1 ≤ i → i ≤ n → ∀ r ∈ I, ∀ x, ‖iteratedFDeriv ℝ i (Y r) x‖ ≤ D^i) →
    (∀ i, i ≤ n → ∀ r ∈ I, MemLp (iteratedFDeriv ℝ i (b r)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ i (b r)) 2 μ ≤ M i) →
    MemLp (iteratedFDeriv ℝ n (fun x => Y t x-x)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ n (fun x => Y t x-x)) 2 μ ≤
        |(t:ℝ)-(s:ℝ)| * (((n.factorial:ℝ)*D^n)*C^(1/2:ℝ)*∑ i : Fin (n+1), M i.val) := by
  intro I Y b hMap hY hVelocity
  let F (z : SpaceTime) := iteratedFDeriv ℝ n (b z.1 ∘ Y z.1) z.2
  let L := ((n.factorial:ℝ)*D^n)*C^(1/2:ℝ)
  let B := L*∑ i : Fin (n+1), M i.val
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hB : 0 ≤ B := mul_nonneg hL (Finset.sum_nonneg fun i _ => hM i.val)
  obtain ⟨hF,hInt⟩ := completeParticleFlow_displacementJet_integral hT A hP hEq hV s t hInv n
  have hSlices (r : ℝ) (hr : r ∈ I) :
      MemLp (fun x => F (r,x)) 2 μ ∧ (eLpNorm (fun x => F (r,x)) 2 μ).toReal ≤ B := by
    have hv : ContDiff ℝ ∞ (b r) := A.smooth (projIcc 0 T hT r)
    let eval : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ (projIcc 0 T hT r)
    have hYr : ContDiff ℝ ∞ (Y r) := by
      change ContDiff ℝ ∞ (eval ∘ (P ∘ V))
      exact eval.contDiff.comp (hP.comp hV)
    obtain ⟨hLp,hNorm⟩ := weighted_lpNorm_iteratedFDeriv_comp_of_map_le hYr hv hC hD
      (hMap r hr) n (fun i hi hi' => hY i hi hi' r hr)
      (fun i hi => (hVelocity i hi r hr).1)
    change MemLp (iteratedFDeriv ℝ n (b r ∘ Y r)) 2 μ ∧ _ ≤ _
    refine ⟨hLp,?_⟩
    rw [toReal_eLpNorm hLp.1]
    exact hNorm.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => (hVelocity i.val (Nat.le_of_lt_succ i.isLt) r hr).2) hL)
  have hAE : ∀ᵐ r ∂volume.restrict (uIcc (s:ℝ) (t:ℝ)),
      MemLp (fun x => F (r,x)) 2 μ ∧ (eLpNorm (fun x => F (r,x)) 2 μ).toReal ≤ B := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with r hr
    exact hSlices r (uIcc_subset_Icc s.property t.property hr)
  obtain ⟨hLp,hNorm⟩ := EulerLpParameterIntegral.intervalIntegral_memLp_and_bound_between
    (s:ℝ) t μ F hF.aestronglyMeasurable B hB hAE
  have hRep : (fun x => ∫ r in (s:ℝ)..(t:ℝ), F (r,x)) =
      iteratedFDeriv ℝ n (fun x => Y t x-x) := funext fun x => (hInt x).symm
  rw [toReal_eLpNorm hLp.1] at hNorm
  rw [hRep] at hLp hNorm
  exact ⟨hLp,hNorm⟩

end ChaplyginBlowup.Acoustic
