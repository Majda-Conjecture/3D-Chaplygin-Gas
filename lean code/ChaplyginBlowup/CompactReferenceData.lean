import ChaplyginBlowup.ExteriorCutoff
import ChaplyginBlowup.Gluing

/-! The two actual truncated data sets in the compact-data argument of
Theorem 1.1, including the exact initial trace of the glued solution. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Gluing

open Acoustic

private def cutData (χ : Space → ℝ) (d : Data) : Data :=
  ⟨fun x => χ x • d.v x,fun x => 1+χ x*(d.ρ x-1)⟩

def compactReferenceData (R : ℝ) (d : Data) : Data := cutData (outerCutoff R) d

def compactExteriorData (R : ℝ) (d : Data) : Data :=
  cutData (fun x => (1-outerCutoff (R/8) x)*outerCutoff R x) d

theorem compactReferenceData_eq_inside {R : ℝ} (hR : 0 < R) (d : Data)
    {x : Space} (hx : ‖x‖ ≤ R) :
    (compactReferenceData R d).v x = d.v x ∧ (compactReferenceData R d).ρ x = d.ρ x := by
  simp [compactReferenceData,cutData,outerCutoff_inner hR hx]

theorem compactExteriorData_eq_referenceData_on_outer_annulus {R : ℝ} (hR : 0 < R)
    (d : Data) {x : Space} (hx : R/4 ≤ ‖x‖) :
    (compactExteriorData R d).v x = (compactReferenceData R d).v x ∧
      (compactExteriorData R d).ρ x = (compactReferenceData R d).ρ x := by
  have h : 2*(R/8) ≤ ‖x‖ := by linarith only [hx]
  simp [compactExteriorData,compactReferenceData,cutData,outerCutoff_outer (by positivity : 0 < R/8) h]

theorem compactExteriorData_eq_equilibrium_outside {R : ℝ} (hR : 0 < R) (d : Data)
    {x : Space} (hx : 2*R ≤ ‖x‖) :
    (compactExteriorData R d).v x = 0 ∧ (compactExteriorData R d).ρ x = 1 := by
  simp [compactExteriorData,cutData,outerCutoff_outer hR hx]

theorem compactReferenceData_lower_density {R b : ℝ} (d : Data)
    (hLow : ∀ x, b ≤ d.ρ x) (x : Space) :
    min b 1 ≤ (compactReferenceData R d).ρ x := by
  have hχ := outerCutoff_range R x
  let c := min b 1
  let χ := outerCutoff R x
  have h₁ : 0 ≤ χ * (d.ρ x-c) :=
    mul_nonneg hχ.1 (sub_nonneg.mpr ((min_le_left b 1).trans (hLow x)))
  have h₂ : 0 ≤ (1-χ) * (1-c) :=
    mul_nonneg (sub_nonneg.mpr hχ.2) (sub_nonneg.mpr (min_le_right b 1))
  change c ≤ 1 + χ*(d.ρ x-1)
  nlinarith only [h₁,h₂]

/-- The exact glued initial trace is the single radius-R cutoff. -/
theorem join_trace_eq_compactReferenceData {R : ℝ} (hR : 0 < R) {u w : Flow}
    (hw : w.trace = compactExteriorData R u.trace) :
    (join u w (R/2)).trace = compactReferenceData R u.trace := by
  have h (x : Space) :
      (join u w (R/2)).trace.v x = (compactReferenceData R u.trace).v x ∧
        (join u w (R/2)).trace.ρ x = (compactReferenceData R u.trace).ρ x := by
    by_cases hx : ‖x‖ < R/2
    · have hIn := compactReferenceData_eq_inside hR u.trace (show ‖x‖ ≤ R by linarith)
      exact ⟨by simpa only [Flow.trace,join,if_pos hx] using hIn.1.symm,
        by simpa only [Flow.trace,join,if_pos hx] using hIn.2.symm⟩
    · have hOut := compactExteriorData_eq_referenceData_on_outer_annulus hR u.trace
        (show R/4 ≤ ‖x‖ by linarith [(not_lt.mp hx)])
      rw [← hw] at hOut
      exact ⟨by simpa only [Flow.trace,join,if_neg hx] using hOut.1,
        by simpa only [Flow.trace,join,if_neg hx] using hOut.2⟩
  change Data.mk (join u w (R/2)).trace.v (join u w (R/2)).trace.ρ =
    Data.mk (compactReferenceData R u.trace).v (compactReferenceData R u.trace).ρ
  exact congrArg₂ Data.mk (funext fun x => (h x).1) (funext fun x => (h x).2)

end ChaplyginBlowup.Gluing
