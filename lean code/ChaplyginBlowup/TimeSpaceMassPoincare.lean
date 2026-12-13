import ChaplyginBlowup.TimeSpaceOperatorField
import ChaplyginBlowup.TimeSobolevMap

/-! The weighted two-endpoint estimate for actual time and space multipliers. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.TimeSobolev

variable {α E F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {μ : Measure α}

/-- For a static spatial coefficient, the time multiplier applies the same
bounded spatial operator at almost every time. -/
theorem spaceTimeCoefficient_const {T : ℝ} (B : α → E →L[ℝ] G) (hB : MemLp B ∞ μ)
    (u : TimeL2 T (Lp E 2 μ)) :
    spaceTimeCoefficient (fun _ => B) (fun _ => hB)
      (memLp_top_const (operatorFieldOnL2 μ (hB.toLp B))) u =
        (operatorFieldOnL2 μ (hB.toLp B)).compLpL 2 (timeMeasure T) u := by
  apply Lp.ext
  filter_upwards [spaceTimeCoefficient_ae (fun _ => B) (fun _ => hB) (T := T)
      (memLp_top_const (operatorFieldOnL2 μ (hB.toLp B))) u,
    (operatorFieldOnL2 μ (hB.toLp B)).coeFn_compLpL u] with t ha hb
  rw [ha, hb]
  rfl

/-- Pointwise comparison with one stationary spatial multiplier yields the
two-endpoint Poincaré estimate with the manuscript's single comparison factor. -/
theorem H10_spaceTimeCoefficient_poincare {T : ℝ} (hT : 0 < T)
    (A : ℝ → α → E →L[ℝ] F) (B : α → E →L[ℝ] G)
    (hA : ∀ t, MemLp (A t) ∞ μ) (hB : MemLp B ∞ μ)
    (htA : MemLp (spatialCoefficient A hA) ∞ (timeMeasure T))
    {r : ℝ} (hr : 0 ≤ r)
    (hlo : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, ∀ v, ‖B x v‖ ≤ ‖A t x v‖)
    (hhi : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, ∀ v, ‖A t x v‖ ≤ r * ‖B x v‖)
    {g : Graph T (Lp E 2 μ)} (hg : g ∈ H10 T) :
    ‖spaceTimeCoefficient A hA htA g.fst‖ ≤
      ((T / Real.pi) * r) * ‖spaceTimeCoefficient A hA htA g.snd‖ := by
  let M := spaceTimeCoefficient A hA htA
  let B₀ := operatorFieldOnL2 μ (hB.toLp B)
  let Bt (_ : ℝ) := B
  let hBt (_ : ℝ) : MemLp B ∞ μ := hB
  have hStatic : MemLp (spatialCoefficient Bt hBt) ∞ (timeMeasure T) := memLp_top_const B₀
  have hLow (u : TimeL2 T (Lp E 2 μ)) : ‖B₀.compLpL 2 (timeMeasure T) u‖ ≤ ‖M u‖ := by
    have hcmp : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, ∀ e : E, ‖Bt t x e‖ ≤ 1 * ‖A t x e‖ := by
      simpa only [Bt, one_mul] using hlo
    have h := spaceTimeCoefficient_compare Bt A hBt hA hStatic htA zero_le_one hcmp u
    rw [spaceTimeCoefficient_const B hB] at h
    simpa [M, B₀] using h
  have hHigh (u : TimeL2 T (Lp E 2 μ)) :
      ‖M u‖ ≤ r * ‖B₀.compLpL 2 (timeMeasure T) u‖ := by
    have h := spaceTimeCoefficient_compare A Bt hA hBt htA hStatic hr hhi u
    rw [spaceTimeCoefficient_const B hB] at h
    exact h
  exact H10_mass_poincare hT B₀ M hr hLow hHigh hg

end ChaplyginBlowup.TimeSobolev
