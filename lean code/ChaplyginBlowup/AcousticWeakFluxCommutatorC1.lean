import ChaplyginBlowup.AcousticSpatialWeakProductC1
import ChaplyginBlowup.AcousticWeakFluxSourceIdentity

/-! The actual commutator derivatives under a finite list of C¹
spatial coefficient words, keeping every repeated coordinate slot. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem weakSpatialFluxCommutator_derivative_single_contDiffOne {I : Set ℝ} (hI : IsOpen I)
    {a : SpaceTime → ℝ} {n : ℕ}
    (ha : ∀ k : List Space, k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) (Prod.fst ⁻¹' I))
    {u : List Space → SpaceTime → ℝ} (e : Space) (D : Fin (n+1) → Space)
    (hu : ∀ j : List Space, j.length < n+1 → IsSlabWeakSpatialDerivative I e (u j) (u (e::j))) :
    let l := List.ofFn D
    let A (j : List Space) := orderedDerivative (j.map fun d => ((0,d) : SpaceTime)) a
    let single (z : SpaceTime) := ∑ k : Fin (n+1), u (e::List.ofFn (k.removeNth D)) z*A [D k] z
    let rest := (((derivativePartitions l).filter (fun p => decide (2 ≤ p.1.length))).map
        (fun p z => u (e::p.2) z*A p.1 z)).sum +
      ((commutatorPartitions l).map (fun p z => u p.2 z*A (e::p.1) z)).sum
    IsSlabWeakSpatialDerivative I e (weakSpatialFluxCommutator a u l) (single+rest) := by
  intro l A single rest
  have h := weakSpatialFluxCommutator_derivative_contDiffOne_le hI (l := l)
    (fun j hj => ha j (by simpa only [l,List.length_ofFn] using hj))
    (fun j hj => hu j (by simpa only [l,List.length_ofFn] using hj))
  let f (p : List Space × List Space) (z : SpaceTime) := u (e::p.2) z*A p.1 z
  have hEval (s : List (List Space × List Space)) (z : SpaceTime) :
      (s.map f).sum z = (s.map fun p => f p z).sum := by
    induction s with
    | nil => rfl
    | cons p s ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]
  have hSplit : ((commutatorPartitions l).map f).sum = (fun z => ∑ k, f ([D k],List.ofFn (k.removeNth D)) z)+
      (((derivativePartitions l).filter (fun p => decide (2 ≤ p.1.length))).map f).sum := by
    funext z
    simp only [Pi.add_apply,hEval]
    exact derivativePartitions_nonempty_sum_split D (fun p => f p z)
  change IsSlabWeakSpatialDerivative I e _ (((commutatorPartitions l).map f).sum+
    ((commutatorPartitions l).map (fun p z => u p.2 z*A (e::p.1) z)).sum) at h
  rw [hSplit] at h
  simpa only [single,rest,f,add_assoc] using h

theorem weakSpatialFluxCommutator_derivative_coordinate_contDiffOne {I₀ : Set ℝ} (hI₀ : IsOpen I₀)
    {a : SpaceTime → ℝ} {n : ℕ}
    (ha : ∀ k : List Space, k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) (Prod.fst ⁻¹' I₀))
    {u : List Space → SpaceTime → ℝ} {e : Space} (I : Fin (n+1) → Fin 3)
    (hu : ∀ j : List Space, j.length < n+1 → IsSlabWeakSpatialDerivative I₀ e (u j) (u (e::j))) :
    IsSlabWeakSpatialDerivative I₀ e (weakSpatialFluxCommutator a u (List.ofFn (fun j => axis (I j))))
      (weakFluxFirstTerm I e a u+weakFluxDerivativeRemainder I e a u) := by
  exact weakSpatialFluxCommutator_derivative_single_contDiffOne hI₀ ha e (fun j => axis (I j)) hu

theorem weakAcousticScalarCommutator_derivative_of_contDiffOne_coefficients {I : Set ℝ} (hI : IsOpen I)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {n : ℕ}
    (hc : ContDiffOn ℝ 1 c (Prod.fst ⁻¹' I)) (hv : ContDiffOn ℝ 1 v (Prod.fst ⁻¹' I))
    (hc₃ : ∀ k : List Space, k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)^3)) (Prod.fst ⁻¹' I))
    (hV : ∀ (i : Fin 3) (k : List Space), k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => v z i)) (Prod.fst ⁻¹' I))
    (J : Fin (n+1) → Fin 3) (d : Fin 3) (U : List Space → Variables ℝ)
    (hp : ∀ l : List Space, l.length < n+1 →
      IsSlabWeakSpatialDerivative I (axis d) (U l).p (U (axis d::l)).p)
    (hq : ∀ i (l : List Space), l.length < n+1 →
      IsSlabWeakSpatialDerivative I (axis d) (fun z => (U l).q z i) (fun z => (U (axis d::l)).q z i)) :
    let l := List.ofFn (fun j => axis (J j))
    let K z := weakAcousticFluxFirstSlot J d (fun w => scalarFluxMap (c w) (v w)) U z
    IsSlabWeakSpatialDerivative I (axis d) (weakAcousticScalarCommutator c v U l)
      (K+scalarFluxDerivativeRemainder J d c v U) := by
  intro l K
  have h := (weakSpatialFluxCommutator_derivative_coordinate_contDiffOne hI hc₃ J hp).sub
    (weakSpatialDerivative_finsetSum Finset.univ fun i _ =>
      weakSpatialFluxCommutator_derivative_coordinate_contDiffOne hI (hV i) J (hq i))
  apply h.congr_derivative hI.measurableSet
  intro z hz
  have ho := (hI.preimage continuous_fst).mem_nhds hz
  rw [Pi.add_apply,show K z = _ from weakScalarFluxFirstSlot_is_commutator J d
    ((hc.contDiffAt ho).differentiableAt (by norm_num)) ((hv.contDiffAt ho).differentiableAt (by norm_num)) U]
  simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_apply,scalarFluxDerivativeRemainder,
    Finset.sum_add_distrib]
  ring

theorem weakAcousticVectorCommutator_derivative_of_contDiffOne_coefficients {I : Set ℝ} (hI : IsOpen I)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {n : ℕ}
    (hc : ContDiffOn ℝ 1 c (Prod.fst ⁻¹' I)) (hv : ContDiffOn ℝ 1 v (Prod.fst ⁻¹' I))
    (hc₀ : ∀ z ∈ Prod.fst ⁻¹' I, c z ≠ 0)
    (hρ : ∀ k : List Space, k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)⁻¹)) (Prod.fst ⁻¹' I))
    (hV : ∀ (i : Fin 3) (k : List Space), k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => v z i)) (Prod.fst ⁻¹' I))
    (J : Fin (n+1) → Fin 3) (d i : Fin 3) (U : List Space → Variables ℝ)
    (hp : ∀ l : List Space, l.length < n+1 →
      IsSlabWeakSpatialDerivative I (axis d) (U l).p (U (axis d::l)).p)
    (hq : ∀ l : List Space, l.length < n+1 →
      IsSlabWeakSpatialDerivative I (axis d) (fun z => (U l).q z i) (fun z => (U (axis d::l)).q z i)) :
    let l := List.ofFn (fun j => axis (J j))
    let G z := weakAcousticFluxFirstSlot J d (fun w => vectorFluxMap (c w) (v w)) U z i
    IsSlabWeakSpatialDerivative I (axis d) (weakAcousticVectorCommutator c v U l i)
      (G+vectorFluxDerivativeRemainder J d i c v U) := by
  intro l G
  have h := (weakSpatialFluxCommutator_derivative_coordinate_contDiffOne hI hρ J hq).sub
    (weakSpatialFluxCommutator_derivative_coordinate_contDiffOne hI (hV i) J hp)
  apply h.congr_derivative hI.measurableSet
  intro z hz
  have ho := (hI.preimage continuous_fst).mem_nhds hz
  rw [Pi.add_apply,show G z = _ from weakVectorFluxFirstSlot_is_commutator J d i
    ((hc.contDiffAt ho).differentiableAt (by norm_num)) ((hv.contDiffAt ho).differentiableAt (by norm_num)) (hc₀ z hz) U]
  simp only [Pi.add_apply,Pi.sub_apply,vectorFluxDerivativeRemainder]
  ring

end ChaplyginBlowup.Acoustic
