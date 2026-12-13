import ChaplyginBlowup.ProjectionShell
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Interchanging the input and output annuli gives the adjoint of the corresponding restriction of the spatial L² projection. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Dyadic
open Helmholtz

theorem restrict_self_adjoint (i : ℤ) (F G : Fields volume) :
    ⟪restrictInput i F,G⟫ = ⟪F,restrictInput i G⟫ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [restrictInput_ae i F, restrictInput_ae i G] with x hf hg
  rw [hf,hg]
  by_cases hx : x ∈ shell i <;> simp [Set.indicator, hx]

theorem restrict_idempotent (i : ℤ) (F : Fields volume) :
    restrictInput i (restrictInput i F) = restrictInput i F := by
  apply Lp.ext
  filter_upwards [restrictInput_ae i (restrictInput i F), restrictInput_ae i F] with x hh h
  rw [hh]
  by_cases hx : x ∈ shell i
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, h, Set.indicator_of_notMem hx]

theorem restrict_norm_le (i : ℤ) (F : Fields volume) : ‖restrictInput i F‖ ≤ ‖F‖ := by
  apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
  rw [ofReal_norm, ofReal_norm, restrictInput_enorm, Lp.enorm_def]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

def shellBlock (i j : ℤ) (F : Fields volume) : Fields volume :=
  restrictInput j (projection volume (restrictInput i F))

theorem shellBlock_adjoint (i j : ℤ) (F G : Fields volume) :
    ⟪shellBlock i j F,G⟫ = ⟪F,shellBlock j i G⟫ := by
  unfold shellBlock
  rw [restrict_self_adjoint, projection, Submodule.inner_starProjection_left_eq_right,
    restrict_self_adjoint]

/-- A one-sided bound on the true projection gives the reverse annular bound with the same constant. -/
theorem shellBlock_reverse_bound (i j : ℤ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ G : Fields volume, ‖shellBlock j i G‖ ≤ C * ‖restrictInput j G‖)
    (F : Fields volume) : ‖shellBlock i j F‖ ≤ C * ‖restrictInput i F‖
    := by
  let v := shellBlock i j F
  have hv : restrictInput j v = v := restrict_idempotent j _
  have he : ⟪v,v⟫ = ⟪restrictInput i F,shellBlock j i v⟫ := by
    calc
      _ = ⟪shellBlock i j (restrictInput i F),v⟫ := by
        change ⟪shellBlock i j F,v⟫ = _
        simp only [shellBlock, restrict_idempotent]
      _ = _ := shellBlock_adjoint i j (restrictInput i F) v
  have hs := h v
  rw [hv] at hs
  have hC : 0 ≤ C * ‖restrictInput i F‖ := mul_nonneg hc (norm_nonneg _)
  change ‖v‖ ≤ _
  by_cases hz : ‖v‖ = 0
  · rw [hz]; exact hC
  have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    ‖v‖ * ‖v‖ = ⟪v,v⟫ := by rw [real_inner_self_eq_norm_sq, pow_two]
    _ = _ := he
    _ ≤ ‖restrictInput i F‖ * ‖shellBlock j i v‖ := real_inner_le_norm _ _
    _ ≤ ‖restrictInput i F‖ * (C * ‖v‖) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = _ := by ring

end ChaplyginBlowup.Dyadic
