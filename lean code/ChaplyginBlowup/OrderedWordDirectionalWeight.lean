import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.OrderedWordClmProductWeight

/-! A single actual coordinate derivative is a subarray of the next
ordered jet. Its measured estimate uses exactly one extra word length. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.DerivativeWeight

variable {D E ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 6500000 in
theorem sum_norm_sq_orderedWordJet_directional (d : ι → D) (u : D → E) (x : D) (m : ℕ) :
    (∑ i, ‖orderedWordJet d (directional (d i) u) x m‖^2) = ‖orderedWordJet d u x (m+1)‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  let φ (w : Fin (m+1) → ι) := ‖(orderedWordJet d u x (m+1)) w‖^2
  have hEq (i : ι) (w : Fin m → ι) :
      ‖(orderedWordJet d (directional (d i) u) x m) w‖^2 = φ (Fin.snoc w i) := by
    change ‖orderedDerivative (List.ofFn (d ∘ w)) (directional (d i) u) x‖^2 =
      ‖orderedDerivative (List.ofFn (d ∘ Fin.snoc w i)) u x‖^2
    rw [List.ofFn_succ_last]
    simp only [Function.comp_def,Fin.snoc_castSucc,Fin.snoc_last,orderedDerivative_append_eq]
    rfl
  simp_rw [hEq]
  let e := Fin.snocEquiv (fun _ : Fin (m+1) => ι)
  calc
    (∑ i, ∑ w : Fin m → ι, φ (Fin.snoc w i)) = ∑ ji : ι × (Fin m → ι), φ (e ji) := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ w, φ w := e.sum_comp _

theorem norm_orderedWordJet_directional_le (d : ι → D) (u : D → E) (x : D) (m : ℕ) (i : ι) :
    ‖orderedWordJet d (directional (d i) u) x m‖ ≤ ‖orderedWordJet d u x (m+1)‖ := by
  have h := single_le_sum (f := fun j : ι => ‖orderedWordJet d (directional (d j) u) x m‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [sum_norm_sq_orderedWordJet_directional] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem memLp_and_lpNorm_orderedWordJet_directional_le {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {p : ℝ≥0∞} (label : X → D) (d : ι → D) (u : D → E) (q : ℝ) (m : ℕ) (i : ι) :
    let U (x : X) := q • orderedWordJet d u (label x) (m+1)
    let V (x : X) := q • orderedWordJet d (directional (d i) u) (label x) m
    MemLp U p ν → AEStronglyMeasurable V ν → MemLp V p ν ∧ lpNorm V p ν ≤ lpNorm U p ν := by
  intro U V hU hV
  have hPt (x : X) : ‖V x‖ ≤ ‖U x‖ := by
    simpa only [U,V,norm_smul] using
      mul_le_mul_of_nonneg_left (norm_orderedWordJet_directional_le d u (label x) m i) (norm_nonneg q)
  refine ⟨hU.norm.mono' hV (Filter.Eventually.of_forall hPt),?_⟩
  simpa only [lpNorm_norm hU.aestronglyMeasurable] using lpNorm_mono_real hU.norm hPt

end ChaplyginBlowup.DerivativeWeight
