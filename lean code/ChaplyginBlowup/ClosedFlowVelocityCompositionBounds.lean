import ChaplyginBlowup.Equation
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The time rates of the initialized flow have bounded spatial
derivatives from the actual velocity and the positive spatial jets of
that flow. -/

noncomputable section

open Set Finset
open scoped ContDiff NNReal
namespace ChaplyginBlowup.Acoustic

theorem exists_closedFlowVelocityComposition_uniformJets {T : ℝ} (X v : ℝ × Space → Space) :
    let I := Icc (0:ℝ) T
    (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ j, 1 ≤ j → ∃ B : ℝ≥0, ∀ (t : I) x, ‖iteratedFDeriv ℝ j (fun y => X (t,y)) x‖ ≤ B) →
    (∀ j, ∃ B : ℝ≥0, ∀ (t : I) x, ‖iteratedFDeriv ℝ j (fun y => v (t,y)) x‖ ≤ B) →
    ∀ n, ∃ B : ℝ≥0, ∀ (t : I) x,
      ‖iteratedFDeriv ℝ n (fun y => v (t,X (t,y))) x‖ ≤ B := by
  classical
  intro I hX hv hXbound hVbound n
  choose V hV using hVbound
  choose F hF using hXbound
  let A (j : ℕ) : ℝ≥0 := if h : 1 ≤ j then F j h else 0
  let C : ℝ≥0 := ∑ j ∈ range (n+1), V j
  let D : ℝ≥0 := 1+∑ j ∈ range (n+1), A j
  have hD : 1 ≤ D := by
    dsimp only [D]
    exact le_add_of_nonneg_right (by positivity)
  have hC' (j : ℕ) (hj : j ≤ n) : V j ≤ C :=
    single_le_sum (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))
  have hD' (j : ℕ) (hj : j ≤ n) : A j ≤ D :=
    (single_le_sum (f := A) (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))).trans
      (le_add_of_nonneg_left (by positivity))
  let B : ℝ≥0 := ⟨(n.factorial:ℝ)*(C:ℝ)*(D:ℝ)^n,by positivity⟩
  refine ⟨B,?_⟩
  intro t x
  have hN : (n:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  apply norm_iteratedFDeriv_comp_le (hv t) (hX t) hN x
  · intro j hj
    exact (hV j t (X (t,x))).trans (NNReal.coe_le_coe.mpr (hC' j hj))
  · intro j hj₁ hj
    have h := (hF j hj₁ t x).trans (NNReal.coe_le_coe.mpr (by simpa only [A,dif_pos hj₁] using hD' j hj))
    exact h.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (NNReal.coe_le_coe.mpr hD) hj₁)

end ChaplyginBlowup.Acoustic
