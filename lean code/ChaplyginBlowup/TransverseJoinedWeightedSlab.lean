import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Join the history and forward slice estimates at the actual activation
value of the same closed solution. The exponent can be two or infinity. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace V]

set_option maxHeartbeats 2500000 in
theorem joinedHistoryForward_lpNorm_le
    {T : ℝ} (s : Icc (0:ℝ) T) (ν : Measure V) (p : ℝ≥0∞)
    (W : V → Trace T E) (W₀ : V → Trace (s:ℝ) E) (g : Trace T ℝ)
    {H K M : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hg : ∀ t : Icc (0:ℝ) T, t ≤ s → g t = 1)
    (hMatch : ∀ (x : V) (t : Icc (0:ℝ) T) (ht : t ≤ s), W x t = W₀ x ⟨t,t.property.1,ht⟩)
    (hHistory : ∀ r : Icc (0:ℝ) (s:ℝ), MemLp (fun x => W₀ x r) p ν ∧
      lpNorm (fun x => W₀ x r) p ν ≤ H)
    (hForward : ∀ t : Icc (0:ℝ) T, s ≤ t →
      MemLp (fun x => (g t)⁻¹ • W x t) p ν ∧
      lpNorm (fun x => (g t)⁻¹ • W x t) p ν ≤
        K*(lpNorm (fun x => (g s)⁻¹ • W x s) p ν+((t:ℝ)-(s:ℝ))*M)) :
    ∀ t : Icc (0:ℝ) T, MemLp (fun x => (g t)⁻¹ • W x t) p ν ∧
      lpNorm (fun x => (g t)⁻¹ • W x t) p ν ≤ (1+K)*(H+(T-(s:ℝ))*M) := by
  let w (t : Icc (0:ℝ) T) (x : V) := (g t)⁻¹ • W x t
  have hPast (t : Icc (0:ℝ) T) (ht : t ≤ s) : MemLp (w t) p ν ∧ lpNorm (w t) p ν ≤ H := by
    have he : w t = fun x => W₀ x ⟨t,t.property.1,ht⟩ := by
      funext x
      change (g t)⁻¹ • W x t = W₀ x ⟨t,t.property.1,ht⟩
      rw [hg t ht,inv_one,one_smul,hMatch x t ht]
    rw [he]
    exact hHistory ⟨t,t.property.1,ht⟩
  have hInit := (hPast s le_rfl).2
  have hLength : 0 ≤ (T-(s:ℝ))*M := mul_nonneg (sub_nonneg.mpr s.property.2) hM
  have hSize := add_nonneg hH hLength
  intro t
  rcases le_total t s with ht | ht
  · obtain ⟨hMem,hNorm⟩ := hPast t ht
    exact ⟨hMem,hNorm.trans ((le_add_of_nonneg_right hLength).trans
      (le_mul_of_one_le_left hSize (le_add_of_nonneg_right hK)))⟩
  · obtain ⟨hMem,hNorm⟩ := hForward t ht
    have hDuration : ((t:ℝ)-(s:ℝ))*M ≤ (T-(s:ℝ))*M :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right t.property.2 _) hM
    exact ⟨hMem,hNorm.trans ((mul_le_mul_of_nonneg_left (add_le_add hInit hDuration) hK).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hSize))⟩

end ChaplyginBlowup.Ray
