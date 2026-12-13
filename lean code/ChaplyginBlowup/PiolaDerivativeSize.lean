import ChaplyginBlowup.PiolaSpatialRegularity
import ChaplyginBlowup.SeedGevreyWordProducts

/-!
Read the derivative bound on the fixed projected Jacobi solution.
Only lower orders of the solution occur in the commutator, and
the coefficient terms of order one can be read separately.
-/

noncomputable section

open Set MeasureTheory ContinuousLinearMap Finset
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem norm_list_sum_coefficients {T : ℝ}
    (A : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T) (u : List Space → spaceFirstL2 T)
    (l : List (List Space × List Space)) :
    ‖(l.map (fun p => A p.1 (u p.2))).sum‖ ≤
      (l.map (fun p => ‖A p.1‖*‖u p.2‖)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add ((A p.1).le_opNorm (u p.2)) ih)

theorem piolaProjectedDerivative_norm_le {T κ : ℝ} (hT : 0 < T)
    (A : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T) (u : List Space → spaceFirstL2 T)
    (d : List Space → spaceFirstL2 T) (l : List Space)
    (hBound : κ*‖u l‖ ≤ ‖(slabSpatialPiolaSubspace hT).starProjection
      (d l-spatialWeakCommutator A u l)‖) :
    κ*‖u l‖ ≤ ‖d l‖+
      ((commutatorPartitions l).map (fun p => ‖A p.1‖*‖u p.2‖)).sum := by
  refine (hBound.trans ((slabSpatialPiolaSubspace hT).norm_starProjection_apply_le _)).trans ?_
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_list_sum_coefficients A u _))

theorem piolaProjectedDerivative_firstOrder_split {T κ : ℝ} (hT : 0 < T)
    (A : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T) (u : List Space → spaceFirstL2 T)
    (d : List Space → spaceFirstL2 T) {n : ℕ} (I : Fin (n+1) → Space)
    (hBound : κ*‖u (List.ofFn I)‖ ≤ ‖(slabSpatialPiolaSubspace hT).starProjection
      (d (List.ofFn I)-spatialWeakCommutator A u (List.ofFn I))‖) :
    κ*‖u (List.ofFn I)‖ ≤ ‖d (List.ofFn I)‖+
      (∑ k : Fin (n+1), ‖A [I k]‖*‖u (List.ofFn (k.removeNth I))‖)+
      ((((derivativePartitions (List.ofFn I)).filter (fun p => decide (2 ≤ p.1.length))).map
        (fun p => ‖A p.1‖*‖u p.2‖))).sum := by
  have h := piolaProjectedDerivative_norm_le hT A u d (List.ofFn I) hBound
  unfold commutatorPartitions at h
  rw [derivativePartitions_nonempty_sum_split,← add_assoc] at h
  exact h

/-- Summing the actual fixed-space inverse bound over ordered
coordinate derivatives keeps the exact binomial coefficients. The
fixed projection comes from the periodic Euler argument and the
word convolution from OpenAI's Euler development. -/
theorem piolaProjectedDerivative_wordSum_le {T κ : ℝ} (hT : 0 < T)
    (A : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T) (u d : List Space → spaceFirstL2 T)
    (m : ℕ)
    (hBound : ∀ I : Fin m → Fin 3, let l := (List.ofFn I).map axis
      κ*‖u l‖ ≤ ‖(slabSpatialPiolaSubspace hT).starProjection (d l-spatialWeakCommutator A u l)‖) :
    let C (l : List (Fin 3)) := ‖A (l.map axis)‖
    let Y (l : List (Fin 3)) := ‖u (l.map axis)‖
    let F (l : List (Fin 3)) := ‖d (l.map axis)‖
    κ*Seed.coordinateWordSum Y m ≤ Seed.coordinateWordSum F m+
      ∑ j ∈ range m, (m.choose (j+1):ℝ)*Seed.coordinateWordSum C (j+1)*
        Seed.coordinateWordSum Y (m-(j+1)) := by
  intro C Y F
  have h (I : Fin m → Fin 3) :
      κ*‖u ((List.ofFn I).map axis)‖ ≤
        ‖d ((List.ofFn I).map axis)‖+‖spatialWeakCommutator A u ((List.ofFn I).map axis)‖ :=
    ((hBound I).trans ((slabSpatialPiolaSubspace hT).norm_starProjection_apply_le _)).trans
      (norm_sub_le _ _)
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun I _ => h I)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hSum
  exact hSum.trans (add_le_add le_rfl (Seed.spatialWeakCommutator_coordinateWordSum_le A u m))

end ChaplyginBlowup.Acoustic
