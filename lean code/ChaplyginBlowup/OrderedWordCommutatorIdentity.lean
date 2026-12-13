import ChaplyginBlowup.OrderedPositionPartitions
import ChaplyginBlowup.OrderedWordL2ProductBound

/-! Identify the array of the actual ordered commutator with the
positive-order coefficient terms indexed by the original positions. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup

variable {D ι E F : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Euclidean array of all ordered coordinate words of length `m`. -/
def orderedWordJet {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d : ι → D) (u : D → H) (x : D) (m : ℕ) : FiniteL2Array (Fin m → ι) H :=
  WithLp.toLp 2 (fun w => orderedDerivative (List.ofFn (d ∘ w)) u x)

omit [Fintype ι] in
theorem orderedWordCoefficientTerms_apply (B : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)
    (a : (j : ℕ) → FiniteL2Array (Fin j → ι) (E →L[ℝ] F))
    (u : (j : ℕ) → FiniteL2Array (Fin j → ι) E) (m : ℕ) (w : Fin m → ι) :
    orderedWordCoefficientTerms B a u m w =
      ∑ j ∈ range m, ∑ s ∈ (univ : Finset (Fin m)).powersetCard (j+1),
        B (a s.card (splitOrderedWord s ι w).1) (u (m-s.card) (splitOrderedWord s ι w).2) := by
  let eval : FiniteL2Array (Fin m → ι) F →L[ℝ] F := PiLp.proj 2 (fun _ : Fin m → ι => F) w
  change eval (∑ j ∈ range m, ∑ s ∈ (univ : Finset (Fin m)).powersetCard (j+1),
    WithLp.toLp 2 (fun q => B (a s.card (splitOrderedWord s ι q).1)
      (u (m-s.card) (splitOrderedWord s ι q).2))) = _
  simp only [map_sum]
  rfl

set_option maxHeartbeats 4500000 in
omit [Fintype ι] in
theorem orderedWord_frozen_forcing_eq
    {O : Set D} (hO : IsOpen O) {x : D} (hx : x ∈ O)
    (d : ι → D) (A : D → E →L[ℝ] F) (u : D → E) (g : D → F)
    (hA : ContDiffOn ℝ ∞ A O) (hu : ContDiffOn ℝ ∞ u O) (hg : ContDiffOn ℝ ∞ g O) (m : ℕ) :
    orderedWordJet d (fun y => (A y-A x) (u y)+g y) x m = orderedWordJet d g x m +
      orderedWordCoefficientTerms (ContinuousLinearMap.apply ℝ F).flip
        (orderedWordJet d A x) (orderedWordJet d u x) m := by
  apply PiLp.ext
  intro w
  let ds := List.ofFn (d ∘ w)
  have hsub : ContDiffOn ℝ ∞ (fun y => (A y-A x) (u y)) O :=
    (hA.sub contDiffOn_const).clm_apply hu
  have hp : ContDiffOn ℝ ∞ (fun y => A y (u y)) O := hA.clm_apply hu
  have hp₀ : ContDiffOn ℝ ∞ (fun y => A x (u y)) O := (A x).contDiff.comp_contDiffOn hu
  have he : EqOn (fun y => (A y-A x) (u y)) (fun y => A y (u y)-A x (u y)) O :=
    fun _ _ => rfl
  change orderedDerivative ds (fun y => (A y-A x) (u y)+g y) x = orderedDerivative ds g x+
    orderedWordCoefficientTerms (ContinuousLinearMap.apply ℝ F).flip
      (orderedWordJet d A x) (orderedWordJet d u x) m w
  rw [orderedDerivative_add hO ds hsub hg hx]
  change orderedDerivative ds (fun y => (A y-A x) (u y)) x+orderedDerivative ds g x = _
  rw [orderedDerivative_congr hO ds he hx,orderedDerivative_sub hO ds hp hp₀ hx]
  change orderedDerivative ds (fun y => A y (u y)) x-
    orderedDerivative ds ((A x) ∘ u) x+orderedDerivative ds g x = _
  rw [orderedDerivative_map hO ds (A x) hu hx]
  change orderedCommutator ds A u x+orderedDerivative ds g x = _
  rw [add_comm (orderedCommutator ds A u x),orderedWordCoefficientTerms_apply]
  apply congrArg (fun v : F => orderedDerivative ds g x+v)
  rw [orderedCommutator_eq_sum hO ds hA hu hx]
  change (((derivativePartitions (List.ofFn (d ∘ w))).filter fun p => !p.1.isEmpty).map
    (fun p => orderedDerivative p.1 A x (orderedDerivative p.2 u x))).sum = _
  rw [derivativePartitions_positive_sum_positions]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  have hLeft : List.ofFn (d ∘ (splitOrderedWord s ι w).1) = s.sort.map (d ∘ w) := by
    rw [← List.map_ofFn,ofFn_splitOrderedWord_fst,List.map_map]
  have hRight : List.ofFn (d ∘ (splitOrderedWord s ι w).2) = (sᶜ).sort.map (d ∘ w) := by
    rw [← List.map_ofFn,ofFn_splitOrderedWord_snd,List.map_map]
  change orderedDerivative (s.sort.map (d ∘ w)) A x (orderedDerivative ((sᶜ).sort.map (d ∘ w)) u x) =
    orderedDerivative (List.ofFn (d ∘ (splitOrderedWord s ι w).1)) A x
      (orderedDerivative (List.ofFn (d ∘ (splitOrderedWord s ι w).2)) u x)
  rw [hLeft,hRight]

theorem norm_orderedWord_frozen_forcing_le
    {O : Set D} (hO : IsOpen O) {x : D} (hx : x ∈ O)
    (d : ι → D) (A : D → E →L[ℝ] F) (u : D → E) (g : D → F)
    (hA : ContDiffOn ℝ ∞ A O) (hu : ContDiffOn ℝ ∞ u O) (hg : ContDiffOn ℝ ∞ g O) (m : ℕ) :
    ‖orderedWordJet d (fun y => (A y-A x) (u y)+g y) x m‖ ≤ ‖orderedWordJet d g x m‖ +
      ∑ j ∈ range m, (m.choose (j+1):ℝ)*
        (‖orderedWordJet d A x (j+1)‖*‖orderedWordJet d u x (m-(j+1))‖) := by
  rw [orderedWord_frozen_forcing_eq hO hx d A u g hA hu hg m]
  let B : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := (ContinuousLinearMap.apply ℝ F).flip
  have hB : ‖B‖ ≤ 1 := by
    apply B.opNorm_le_bound zero_le_one
    intro a
    rw [one_mul]
    exact le_refl ‖a‖
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_orderedWordCoefficientTerms_le B (orderedWordJet d A x) (orderedWordJet d u x) m).trans ?_
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (norm_nonneg (orderedWordJet d A x (j+1)))

end ChaplyginBlowup
