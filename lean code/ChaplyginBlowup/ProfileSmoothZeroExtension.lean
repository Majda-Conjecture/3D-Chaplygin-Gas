import ChaplyginBlowup.OrderedWordJetWithin
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! In the manuscript the oscillatory profile vanishes off the closed
label support inside the chart. Its zero extension and all jets agree
with the construction there and vanish off that same support. -/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology
namespace ChaplyginBlowup.Ray

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 7000000 in
theorem contDiff_indicator_of_closed_support {O K : Set D} (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    (u : D → E) (hu : ContDiffOn ℝ ∞ u O) (hZero : ∀ x ∈ O, x ∉ K → u x = 0) :
    let U := O.indicator u
    EqOn U u O ∧ ContDiff ℝ ∞ U ∧ tsupport U ⊆ K ∧
      ∀ m, EqOn (iteratedFDeriv ℝ m U) (iteratedFDerivWithin ℝ m u O) O ∧
        tsupport (iteratedFDeriv ℝ m U) ⊆ K := by
  intro U
  have hEq : EqOn U u O := fun x hx => indicator_of_mem hx _
  have hZ : ∀ x ∉ K, U x = 0 := by
    intro x hx
    by_cases h : x ∈ O
    · exact (hEq h).trans (hZero x h hx)
    · exact indicator_of_notMem h _
  have hU : ContDiff ℝ ∞ U := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ K
    · have h := hu.contDiffAt (hO.mem_nhds (hKO hx))
      have hN : ∀ᶠ y in 𝓝 x, y ∈ O := hO.mem_nhds (hKO hx)
      exact h.congr_of_eventuallyEq (hN.mono fun _ hy => hEq hy)
    · have h : ContDiffAt ℝ ∞ (fun _ : D => (0:E)) x := contDiffAt_const
      have hN : ∀ᶠ y in 𝓝 x, y ∉ K := hK.isOpen_compl.mem_nhds hx
      exact h.congr_of_eventuallyEq (hN.mono fun _ hy => hZ _ hy)
  have hSup : tsupport U ⊆ K := closure_minimal (fun x hx => by
    by_contra h; exact hx (hZ x h)) hK
  refine ⟨hEq,hU,hSup,fun m => ⟨?_,tsupport_iteratedFDeriv_subset m |>.trans hSup⟩⟩
  intro x hx
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn (hU.contDiffAt.of_le hm) hx]
  exact iteratedFDerivWithin_congr hEq hx m

end ChaplyginBlowup.Ray
