import ChaplyginBlowup.SoundSpeedHomogeneousAgmon
import ChaplyginBlowup.Endpoint
import ChaplyginBlowup.TimeSobolevTrace

/-! The homogeneous estimate passes to the closed endpoint using the
same physical sound-speed trace. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic Sobolev Newtonian TimeSobolev

set_option maxHeartbeats 5700000 in
theorem soundSpeed_closedSup_of_gradientTraces {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (c : Icc (0:ℝ) T → Space → ℝ) (hc : ∀ t, ContDiff ℝ ∞ (c t))
    (hTime : ∀ x, Continuous (fun t => c t x))
    (hCompact : ∀ t : Icc (0:ℝ) T, (t:ℝ) < T → HasCompactSupport (fun x => c t x-1))
    (G : List (Fin 3) → Trace T (HilbertSpatialL2 Space))
    (hG : ∀ l t, (G l t : Space → Space) =ᵐ[volume] orderedDerivative (l.map axis) (gradient (c t)))
    (hBound : ∀ l : List (Fin 3), l.length ≤ 1 → ‖G l‖ ≤ K) :
    ∀ (t : Icc (0:ℝ) T) (x : Space), ‖c t x-1‖ ≤ 6*Real.sqrt agmonSphereCost*K := by
  have hNorm (l : List (Fin 3)) (hl : l.length ≤ 1) (t : Icc 0 T) :
      let D := orderedDerivative (l.map axis) (gradient (c t))
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ K := by
    intro D
    have hMem : MemLp D 2 (volume : Measure Space) := (Lp.memLp (G l t)).ae_eq (hG l t)
    have he : ‖G l t‖ = lpNorm D 2 volume := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hG l t), toReal_eLpNorm hMem.1]
    exact ⟨hMem,he.symm.trans_le (((G l).norm_coe_le_norm t).trans (hBound l hl))⟩
  intro t x
  have ht := EndpointState.dense_before_end hT t
  have hClosed : IsClosed {s : Icc (0:ℝ) T | ‖c s x-1‖ ≤ 6*Real.sqrt agmonSphereCost*K} :=
    isClosed_le ((hTime x).sub continuous_const).norm continuous_const
  apply closure_minimal ?_ hClosed ht
  intro s hs
  have h₀ : MemLp (gradient (c s)) 2 (volume : Measure Space) ∧ lpNorm (gradient (c s)) 2 volume ≤ K :=
    hNorm [] (by decide) s
  have h₁ := fun i : Fin 3 => hNorm [i] (by simp) s
  have h := soundSpeed_homogeneousAgmon_of_gradient (hc s) (hCompact s hs) hK hK h₀.1 h₀.2 h₁ x
  change ‖c s x-1‖ ≤ 6*Real.sqrt agmonSphereCost*K
  simpa only [← pow_two,Real.sqrt_sq hK] using h

end ChaplyginBlowup.Seed
