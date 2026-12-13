import ChaplyginBlowup.ClosedProfileAngularParameterIntegral
import ChaplyginBlowup.WeightedSlabJetNorm

/-! The normalized angular primitive commutes with every physical derivative
word on the actual closed parameter slab; the normalization is differentiated
along with the indefinite integral. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff Interval
namespace ChaplyginBlowup.Angle

theorem orderedDerivativeWithin_normalizedPrimitive {X E : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set X} (hs : IsClosed S) (hC : Convex ℝ S) (hU : UniqueDiffOn ℝ S)
    {p : ℝ} (hp : 0 ≤ p) {F : X × ℝ → E} (hf : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ)))
    (l : List X) {x : X} (hx : x ∈ S) (θ : ℝ) :
    orderedDerivativeWithin S l (fun y => normalizedPrimitive p (fun s => F (y,s)) θ) x =
      normalizedPrimitive p (fun s => orderedDerivativeWithin S l (fun y => F (y,s)) x) θ := by
  let J (w : X × ℝ) := ∫ s in 0..w.2, F (w.1,s)
  let B (y : X) := J (y,θ)
  let M (y : X) := averageOf p (fun s => J (y,s))
  let L := -(ContinuousLinearMap.id ℝ E)
  have hJ : ContDiffOn ℝ ∞ J (S ×ˢ (univ : Set ℝ)) := by
    simpa only [normalizedPrimitive,averageOf,inv_zero,zero_smul,sub_zero,J] using
      normalizedPrimitive_contDiffOn_product hs hC hU (p := 0) le_rfl hf
  have hB : ContDiffOn ℝ ∞ B S := hJ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ h => ⟨h,mem_univ θ⟩)
  have hM : ContDiffOn ℝ ∞ M S := (intervalIntegral_contDiffOn_product hs hC hU hp hJ).const_smul _
  have repr : (fun y => normalizedPrimitive p (fun s => F (y,s)) θ) = B+(L ∘ M) :=
    funext fun y => sub_eq_add_neg _ _
  rw [repr,Acoustic.orderedDerivativeWithin_add_eq hU hB (L.contDiff.comp_contDiffOn hM) l hx,Pi.add_apply,
    orderedDerivativeWithin_map hU hM L l hx]
  change orderedDerivativeWithin S l (fun y => ∫ s in 0..θ, F (y,s)) x +
    -(orderedDerivativeWithin S l (fun y => averageOf p (fun s => J (y,s))) x) = _
  rw [orderedDerivativeWithin_parameterInterval hs hC hU 0 θ hf l hx,orderedDerivativeWithin_angleAverage hs hC hU hp hJ l hx]
  have slice (s : ℝ) : orderedDerivativeWithin S l (fun y => J (y,s)) x =
      ∫ r in 0..s, orderedDerivativeWithin S l (fun y => F (y,r)) x :=
    orderedDerivativeWithin_parameterInterval hs hC hU 0 s hf l hx
  simp_rw [slice]
  exact (sub_eq_add_neg _ _).symm

end ChaplyginBlowup.Angle
