import ChaplyginBlowup.WeightedFlowShiftedJacobians
import ChaplyginBlowup.ManuscriptFlowOrderShift

/-! A spatial differential pays exactly one order of the same physical
velocity or flow displacement in both norms. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem spatialFDeriv_orderEnvelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Space → E} (hu : ContDiff ℝ ∞ u) (μ : Measure Space) {C G : ℝ}
    (hC : 0 ≤ C) (hG : 1 ≤ G)
    (hL2 : ∀ m, MemLp (iteratedFDeriv ℝ (m+1) u) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ (m+1) u) 2 μ ≤ Real.exp (C*G*(((m+1:ℕ):ℝ)+1)^16))
    (hSup : ∀ m x, ‖iteratedFDeriv ℝ (m+1) u x‖ ≤ Real.exp (C*G*(((m+1:ℕ):ℝ)+1)^16)) :
    ContDiff ℝ ∞ (fderiv ℝ u) ∧ ∀ m,
      let A := iteratedFDeriv ℝ m (fderiv ℝ u)
      let cap := Real.exp ((2:ℝ)^16*C*G*((m:ℝ)+1)^16)
      MemLp A 2 μ ∧ lpNorm A 2 μ ≤ cap ∧ ∀ x, ‖A x‖ ≤ cap := by
  have hu' : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  refine ⟨hu',?_⟩
  intro m A cap
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hShift : Real.exp (C*G*(((m+1:ℕ):ℝ)+1)^16) ≤ cap := by
    have h := manuscriptFlow_orderEnvelope_shift_le hC hG (m := m) (j := m+1) (s := 1) le_rfl
    simpa only [cap,Nat.cast_one,show (1:ℝ)+1=2 by norm_num] using h
  obtain ⟨hM,hV⟩ := hL2 m
  have hNorm (x : Space) : ‖iteratedFDeriv ℝ (m+1) u x‖ = ‖A x‖ := norm_iteratedFDeriv_fderiv.symm
  have hMA := hM.congr_norm (hu'.continuous_iteratedFDeriv hm).aestronglyMeasurable
    (Filter.Eventually.of_forall hNorm)
  refine ⟨hMA,?_,?_⟩
  · rw [← lpNorm_norm hMA.1]
    have hEq : (fun x => ‖A x‖) = fun x => ‖iteratedFDeriv ℝ (m+1) u x‖ := funext fun x => (hNorm x).symm
    rw [hEq,lpNorm_norm hM.1]
    exact hV.trans hShift
  · intro x
    rw [← hNorm x]
    exact (hSup m x).trans hShift

end ChaplyginBlowup.Acoustic
