import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Use the background Sobolev norm in (3.74) to bound the actual
velocity, sound speed, and mass residual derivatives in the pressure
coefficients. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 17000000 in
theorem pressureBackground_derivative_norms_of_SobolevTrace
    {T : ℝ} (m : ℕ) {v : SpaceTime → Space} {c γ : SpaceTime → ℝ}
    (U : List Space → Trace T EnergySpace)
    (G : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (hU : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => U l t))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => G l t))
    (hU₀ : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      U [] t x = energyPairMap (c (t,x)-1,v (t,x)))
    (hG₀ : ∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) :
    let L₀ := WithLp.fstL 2 ℝ ℝ Space
    let L₁ := WithLp.sndL 2 ℝ ℝ Space
    let B := weightedInverseBackgroundSobolevNorm m U G E
    1 ≤ B ∧ ∀ t : Icc (0:ℝ) T,
      (∀ j ≤ m+1, MemLp (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 volume ≤ (3:ℝ)^(m+1)*B) ∧
      (∀ j ≤ m, MemLp (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 volume ≤ (3:ℝ)^m*B) ∧
      ∀ j ≤ m, MemLp (iteratedFDeriv ℝ j (fun x => γ (t,x))) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => γ (t,x))) 2 volume ≤ (3:ℝ)^m*B := by
  intro L₀ L₁ B
  let F (t : Icc (0:ℝ) T) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hF (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (F t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hL₀ : ‖L₀‖ ≤ 1 := by
    apply L₀.opNorm_le_bound zero_le_one
    intro z
    change ‖z.fst‖ ≤ 1*‖z‖
    simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) z
  have hL₁ : ‖L₁‖ ≤ 1 := by
    apply L₁.opNorm_le_bound zero_le_one
    intro z
    change ‖z.snd‖ ≤ 1*‖z‖
    simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) z
  have hB : 1 ≤ B := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize U (m+2)),
      norm_nonneg (spatialSobolevTraceSize G (m+1)),norm_nonneg (spatialSobolevTraceSize E m)]
  have hUN : ‖spatialSobolevTraceSize U (m+2)‖ ≤ B := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize G (m+1)),norm_nonneg (spatialSobolevTraceSize E m)]
  have hGN : ‖spatialSobolevTraceSize G (m+1)‖ ≤ B := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize U (m+2)),norm_nonneg (spatialSobolevTraceSize E m)]
  have hMajor {j k : ℕ} (hj : j ≤ k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hx₁ : x ≤ 1) (hy₁ : y ≤ B) : (3:ℝ)^j*(x*y) ≤ (3:ℝ)^k*B := by
    rw [← one_mul B]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hj)
      (mul_le_mul hx₁ hy₁ hy zero_le_one) (mul_nonneg hx hy) (by positivity)
  refine ⟨hB,fun t => ⟨?_,?_,?_⟩⟩
  · intro j hj
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace
      (show j ≤ m+2 by omega) L₁ U F hF hU hU₀ t
    exact ⟨h.1,h.2.trans (hMajor hj (norm_nonneg _) (norm_nonneg _) hL₁ hUN)⟩
  · intro j hj
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace
      (show j ≤ m+2 by omega) L₀ U F hF hU hU₀ t
    exact ⟨h.1,h.2.trans (hMajor hj (norm_nonneg _) (norm_nonneg _) hL₀ hUN)⟩
  · intro j hj
    let L := ContinuousLinearMap.id ℝ ℝ
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace
      (show j ≤ m+1 by omega) L G (fun s x => γ (s,x)) hγ hG hG₀ t
    exact ⟨h.1,h.2.trans (hMajor hj (norm_nonneg _) (norm_nonneg _)
      (by simp only [L,norm_id,le_refl]) hGN)⟩

end ChaplyginBlowup.Acoustic
