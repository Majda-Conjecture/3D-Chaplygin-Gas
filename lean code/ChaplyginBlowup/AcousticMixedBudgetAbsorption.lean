import ChaplyginBlowup.AcousticClosure

/-! The manuscript's quadratic absorption with the original energy and
local-energy norms represented as extended nonnegative real numbers. -/

noncomputable section

open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 1800000 in
/-- Absorb the two coupled acoustic budgets with constants chosen before the
state and its two actual sources. Finiteness is required only for the budgets
being absorbed, as holds for the compact spatial approximation. -/
theorem combine_mixed_budget_ennreal {k K E A W M cMax : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hW : 0 ≤ W) (hM : 0 ≤ M) (hcMax : 0 ≤ cMax) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {N L I f g η : ℝ≥0∞},
      N ≠ ⊤ → L ≠ ⊤ → I ≠ ⊤ → f ≠ ⊤ → g ≠ ⊤ → η ≤ ENNReal.ofReal δ →
      ENNReal.ofReal k*N^2 ≤ ENNReal.ofReal K*I^2+
        (ENNReal.ofReal E*(2*η*L^2)+9*ENNReal.ofReal W*(N*f+L*g)) →
      L^2 ≤ (ENNReal.ofReal M+2*ENNReal.ofReal cMax)*
        (6*N^2+(ENNReal.ofReal A*(2*η*L^2)+9*ENNReal.ofReal W*(N*f+L*g))) →
      N+L ≤ ENNReal.ofReal C*(I+(f+g)) := by
  obtain ⟨δ,C,hδ,hC,absorb⟩ :=
    combine_energy_bounds hk hK (E := 2*E) (R := 2*A) (W := 9*W) (M := M+2*cMax)
      (by positivity) (by positivity) (by positivity) (by positivity)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro N L I f g η hN hL hI hf hg hsmall hEnergy hLocal
  have hη : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsmall
  have hδ' : η.toReal ≤ δ := by
    simpa [ENNReal.toReal_ofReal hδ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall
  have en := ENNReal.toReal_mono (by finiteness) hEnergy
  have el := ENNReal.toReal_mono (by finiteness) hLocal
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hk.le,ENNReal.toReal_ofReal hK,ENNReal.toReal_ofReal hE,ENNReal.toReal_ofReal hW,
    ENNReal.toReal_ofReal hA,ENNReal.toReal_ofReal hM,ENNReal.toReal_ofReal hcMax] at en el
  have H := absorb (n := N.toReal) (l := L.toReal) (i := I.toReal) (u := f.toReal) (w := g.toReal)
    (η := η.toReal) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hδ'
    (by nlinarith only [en]) (by nlinarith only [el])
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simpa (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le] using H

end ChaplyginBlowup.Acoustic
