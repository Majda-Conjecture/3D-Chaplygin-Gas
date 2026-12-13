import ChaplyginBlowup.ScaledSpatialJetInclusion
import ChaplyginBlowup.SpatialWeakCoordinateWords

/-! Read every actual finite weak word from the normalized spatial graph.
Lowering order discards only the unavailable higher coordinates. -/

noncomputable section

open Finset Set ContinuousLinearMap
namespace ChaplyginBlowup.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def jetIndexOfWord {m : ℕ} (l : List (Fin 3)) (hl : l.length ≤ m) : SpatialJetIndex m :=
  ⟨⟨l.length,Nat.lt_succ_of_le hl⟩,l.get⟩

private theorem jetIndexOfWord_cons {m : ℕ} {l : List (Fin 3)} (i : Fin 3) (hl : l.length < m) :
    jetIndexOfWord (i::l) (by simpa using hl) =
      spatialJetIndexCons i (jetIndexOfWord l hl.le) hl := by
  refine Sigma.ext (Fin.ext rfl) ?_
  apply heq_of_eq
  funext j
  induction j using Fin.cases <;> rfl

private def scaledSpatialCoordinateRead (freq : ℝ) (m : ℕ) (l : List (Fin 3)) :
    scaledSpatialJetGraph (K := E) freq m →L[ℝ] HilbertSpatialL2 E :=
  if hl : l.length ≤ m then
    (spatialJetRead freq m (jetIndexOfWord l hl)).comp (scaledSpatialJetGraph freq m).subtypeL
  else 0

private theorem scaledSpatialCoordinateRead_cons (freq : ℝ) (m : ℕ)
    (U : scaledSpatialJetGraph (K := E) freq m)
    (l : List (Fin 3)) (hl : l.length < m) (i : Fin 3) :
    IsSpatialWeakDerivative (axis i) (scaledSpatialCoordinateRead freq m l U)
      (scaledSpatialCoordinateRead freq m (i::l) U) := by
  simp only [scaledSpatialCoordinateRead, dif_pos hl.le, dif_pos (show (i::l).length ≤ m by
    simpa using hl), comp_apply, Submodule.subtypeL_apply, jetIndexOfWord_cons i hl]
  exact U.property (jetIndexOfWord l hl.le) hl i

/-- Recover all coordinate expansions of the genuine weak spatial jets. -/
def scaledSpatialWordRead (freq : ℝ) (m : ℕ) (w : List Space) :
    scaledSpatialJetGraph (K := E) freq m →L[ℝ] HilbertSpatialL2 E :=
  coordinateJetEvaluation w (scaledSpatialCoordinateRead freq m)

private theorem coordinateJetEvaluation_apply_clm {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : List (Fin 3) → X →L[ℝ] F) (w : List Space) (x : X) :
    coordinateJetEvaluation w P x = coordinateJetEvaluation w (fun l => P l x) := by
  induction w generalizing P with
  | nil => rfl
  | cons e w ih =>
    simp only [coordinateJetEvaluation_cons, _root_.sum_apply, smul_apply, ih]

private theorem coordinateJetEvaluation_congr_at_length {A : Type*} [AddCommMonoid A] [Module ℝ A]
    {f g : List (Fin 3) → A} (w : List Space)
    (h : ∀ l, l.length = w.length → f l = g l) :
    coordinateJetEvaluation w f = coordinateJetEvaluation w g := by
  induction w generalizing f g with
  | nil => exact h [] rfl
  | cons e w ih =>
    simp only [coordinateJetEvaluation_cons]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih (fun l hl => h (i::l) (by simpa using hl))]

private theorem coordinateJetEvaluation_weakDerivative_at_length {e : Space}
    (f g : List (Fin 3) → HilbertSpatialL2 E) (w : List Space)
    (h : ∀ l, l.length = w.length → IsSpatialWeakDerivative e (f l) (g l)) :
    IsSpatialWeakDerivative e (coordinateJetEvaluation w f) (coordinateJetEvaluation w g) := by
  induction w generalizing f g with
  | nil => exact h [] rfl
  | cons d w ih =>
    rw [coordinateJetEvaluation_cons,coordinateJetEvaluation_cons]
    intro φ
    simp only [sum_inner,real_inner_smul_left]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih (fun j => f (i::j)) (fun j => g (i::j))
      (fun j hj => h (i::j) (by simpa using hj)) φ,mul_neg]

theorem scaledSpatialWordRead_nil (freq : ℝ) (m : ℕ)
    (U : scaledSpatialJetGraph (K := E) freq m) :
    scaledSpatialWordRead freq m [] U = spatialJetRead freq m ⟨0,Fin.elim0⟩ U.1 := by
  change scaledSpatialCoordinateRead freq m [] U = _
  have h : jetIndexOfWord ([] : List (Fin 3)) (Nat.zero_le m) = (⟨0,Fin.elim0⟩ : SpatialJetIndex m) := by
    refine Sigma.ext (Fin.ext rfl) ?_
    apply heq_of_eq
    funext i
    exact Fin.elim0 i
  rw [scaledSpatialCoordinateRead,dif_pos (show ([] : List (Fin 3)).length ≤ m from Nat.zero_le m),h]
  rfl

set_option maxHeartbeats 6500000 in
theorem scaledSpatialWordRead_weak (freq : ℝ) (m : ℕ)
    (U : scaledSpatialJetGraph (K := E) freq m) :
    HasSpatialWeakDerivativesTo m (fun w => scaledSpatialWordRead freq m w U) := by
  intro w e hw
  let F (l : List (Fin 3)) := scaledSpatialCoordinateRead freq m l U
  have hW : ∀ l, l.length = w.length → IsSpatialWeakDerivative e (F l)
        (∑ i : Fin 3, e i • F (i::l)) :=
    fun l hl => spatialWeakDerivative_of_axis_family (fun i => F (i::l))
      (scaledSpatialCoordinateRead_cons freq m U l (hl ▸ hw)) e
  have h := coordinateJetEvaluation_weakDerivative_at_length F _ w hW
  simp only [scaledSpatialWordRead,coordinateJetEvaluation_apply_clm]
  change IsSpatialWeakDerivative e (coordinateJetEvaluation w F)
    (coordinateJetEvaluation (e::w) F)
  rw [coordinateJetEvaluation_cons]
  have he : (fun l => ∑ i : Fin 3, e i • F (i::l)) =
      ∑ i : Fin 3, e i • (fun l => F (i::l)) := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply]
  rw [he,map_sum] at h
  simpa only [map_smul] using h

set_option maxHeartbeats 4000000 in
theorem scaledSpatialWordRead_lower {freq : ℝ} (hf : 0 < freq)
    {m n : ℕ} (hmn : m ≤ n) (w : List Space) (hw : w.length ≤ m)
    (U : scaledSpatialJetGraph (K := E) freq n) :
    scaledSpatialWordRead freq m w (lowerScaledSpatialJetGraph hf hmn U) =
      scaledSpatialWordRead freq n w U := by
  simp only [scaledSpatialWordRead, coordinateJetEvaluation_apply_clm]
  apply coordinateJetEvaluation_congr_at_length
  intro l hl
  have h₁ := hl.trans_le hw
  have h₂ := h₁.trans hmn
  simp only [scaledSpatialCoordinateRead, dif_pos h₁, dif_pos h₂, comp_apply, Submodule.subtypeL_apply]
  rw [lowerScaledSpatialJetGraph_read hf]
  rfl

end ChaplyginBlowup.Sobolev
