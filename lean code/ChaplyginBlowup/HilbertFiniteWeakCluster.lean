import ChaplyginBlowup.HilbertWeakCluster
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A common weak limit of a finite family of Hilbert-space sequences. -/

noncomputable section

open Filter Finset
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace ChaplyginBlowup

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι]

/-- Take one weak cluster point of the Hilbert product so that each
component uses the same refining filter. -/
theorem exists_hilbertWeakCluster_finite (U : ℕ → ι → H) {C : ℝ}
    (hU : ∀ n i, ‖U n i‖ ≤ C) :
    ∃ (l : Filter ℕ) (V : ι → H), l.NeBot ∧ l ≤ atTop ∧
      ∀ i φ, Tendsto (fun n => ⟪U n i,φ⟫_ℝ) l (𝓝 ⟪V i,φ⟫_ℝ) := by
  classical
  let P := PiLp 2 (fun _ : ι => H)
  let u (n : ℕ) : P := WithLp.toLp 2 (U n)
  have hNorm (n : ℕ) : ‖u n‖ ≤ Real.sqrt ((Fintype.card ι : ℝ)*C^2) := by
    rw [PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _ : ι, C^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hU n i) 2
      _ = _ := by simp
  obtain ⟨l,v,hl,hle,_,hv⟩ := exists_hilbertWeakCluster u hNorm
  refine ⟨l,fun i => v i,hl,hle,?_⟩
  intro i φ
  have hPair (p : P) : ⟪p,PiLp.single 2 i φ⟫_ℝ = ⟪p i,φ⟫_ℝ := by
    rw [PiLp.inner_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  simpa only [hPair] using hv (PiLp.single 2 i φ)

end ChaplyginBlowup
