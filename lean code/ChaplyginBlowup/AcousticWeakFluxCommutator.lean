import ChaplyginBlowup.AcousticWeakFluxWords
import ChaplyginBlowup.SpatialWeakCommutator
import ChaplyginBlowup.AcousticOrderedSource

/-! Split the gradient of the weak flux commutator by where derivatives fall.
Only the terms with one coefficient derivative use the full order of the state. -/

noncomputable section

open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

private theorem listSum_filter_partition {D E : Type*} [AddCommMonoid E]
    (l : List D) (p : D → Bool) (f : D → E) :
    (l.map f).sum = ((l.filter p).map f).sum+((l.filter fun d => !p d).map f).sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    cases hd : p d <;> simp [hd,ih,add_assoc,add_left_comm]

/-- The part of the differentiated flux containing a derivative of the coefficient. -/
def weakSpatialFluxCommutator (a : SpaceTime → ℝ) (u : List Space → SpaceTime → ℝ)
    (l : List Space) : SpaceTime → ℝ :=
  ((commutatorPartitions l).map (fun j z =>
    u j.2 z*orderedDerivative (j.1.map fun d => ((0,d) : SpaceTime)) a z)).sum

theorem weakSpatialProductWord_split (a : SpaceTime → ℝ) (u : List Space → SpaceTime → ℝ)
    (l : List Space) :
    weakSpatialProductWord a u l = (fun z => u l z*a z)+weakSpatialFluxCommutator a u l := by
  rw [weakSpatialProductWord,listSum_filter_partition _ (fun j => j.1.isEmpty),
    derivativePartitions_empty_left]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,orderedDerivative,
    weakSpatialFluxCommutator,commutatorPartitions]

theorem weakSpatialFluxCommutator_derivative {I : Set ℝ} (hI : IsOpen I)
    {a : SpaceTime → ℝ} (ha : ContDiffOn ℝ ∞ a (Prod.fst ⁻¹' I))
    {u : List Space → SpaceTime → ℝ} {e : Space} {l : List Space}
    (hu : ∀ j : List Space, j.length < l.length → IsSlabWeakSpatialDerivative I e (u j) (u (e::j))) :
    let A (j : List Space) := orderedDerivative (j.map fun d => ((0,d) : SpaceTime)) a
    let L := commutatorPartitions l
    IsSlabWeakSpatialDerivative I e (weakSpatialFluxCommutator a u l)
      ((L.map (fun j z => u (e::j.2) z*A j.1 z)).sum+
        (L.map (fun j z => u j.2 z*A (e::j.1) z)).sum) := by
  intro A L
  let P (j : List Space × List Space) : SpaceTime → ℝ := fun z => u (e::j.2) z*A j.1 z
  let Q (j : List Space × List Space) : SpaceTime → ℝ := fun z => u j.2 z*A (e::j.1) z
  change IsSlabWeakSpatialDerivative I e _ ((L.map P).sum+(L.map Q).sum)
  rw [← List.sum_map_add]
  apply IsSlabWeakSpatialDerivative.listSum L
  intro j hj
  have hA : ContDiffOn ℝ ∞ (A j.1) (Prod.fst ⁻¹' I) :=
    orderedDerivative_contDiffOn (hI.preimage continuous_fst) _ ha
  exact (hu j.2 (commutatorPartitions_right_length hj)).mul_smooth hI hA

/-- Splitting off the single coefficient derivative gives the same ordered
sum, with all repeated coordinate positions retained. -/
theorem weakSpatialFluxCommutator_derivative_single {I : Set ℝ} (hI : IsOpen I)
    {a : SpaceTime → ℝ} (ha : ContDiffOn ℝ ∞ a (Prod.fst ⁻¹' I))
    {u : List Space → SpaceTime → ℝ} (e : Space) {n : ℕ} (D : Fin (n+1) → Space)
    (hu : ∀ j : List Space, j.length < n+1 → IsSlabWeakSpatialDerivative I e (u j) (u (e::j))) :
    let l := List.ofFn D
    let A (j : List Space) := orderedDerivative (j.map fun d => ((0,d) : SpaceTime)) a
    let single (z : SpaceTime) := ∑ k : Fin (n+1), u (e::List.ofFn (k.removeNth D)) z*A [D k] z
    let rest := (((derivativePartitions l).filter (fun p => decide (2 ≤ p.1.length))).map
        (fun p z => u (e::p.2) z*A p.1 z)).sum +
      ((commutatorPartitions l).map (fun p z => u p.2 z*A (e::p.1) z)).sum
    IsSlabWeakSpatialDerivative I e (weakSpatialFluxCommutator a u l) (single+rest) := by
  intro l A single rest
  have h := weakSpatialFluxCommutator_derivative hI ha
    (l := l) (fun j hj => hu j (by simpa only [l,List.length_ofFn] using hj))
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

/-- The one-slot source has linear dependence on the derivative order.
The field in this estimate consists of the actual weak jet representatives. -/
theorem ordered_weak_first_coefficient_bound {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (a : Fin 3 → SpaceTime → E →L[ℝ] F) (u : List Space → SpaceTime → E)
    (z : SpaceTime) :
    let U (I : Fin (n+1) → Fin 3) := u (List.ofFn (fun k => axis (I k)))
    componentNorm (fun (I : Fin (n+1) → Fin 3) w =>
      ∑ k : Fin (n+1), a (I k) w (u (axis i::List.ofFn (fun j => axis (k.removeNth I j))) w)) z ≤
      ((n:ℝ)+1)*componentNorm a z*componentNorm U z := by
  intro U
  let W (J : Fin n → Fin 3) := u (axis i::List.ofFn (fun k => axis (J k)))
  have hUW (J : Fin n → Fin 3) : W J = U (Fin.cons i J) := by
    dsimp only [U,W]
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
  have hNorm : componentNorm W z ≤ componentNorm U z := by
    apply Real.sqrt_le_sqrt
    simp only [hUW]
    calc
      _ ≤ ∑ j : Fin 3, ∑ J : Fin n → Fin 3, ‖U (Fin.cons j J) z‖^2 :=
        Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun J _ => sq_nonneg _) (mem_univ i)
      _ = _ := by
        let f (p : Fin 3 × (Fin n → Fin 3)) := ‖U (Fin.cons p.1 p.2) z‖^2
        exact (Fintype.sum_prod_type f).symm.trans
          (Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin 3)) _ _ (fun _ => rfl))
  exact (ordered_first_coefficient_bound a W z).trans
    (mul_le_mul_of_nonneg_left hNorm (by dsimp [componentNorm]; positivity))

end ChaplyginBlowup.Acoustic
