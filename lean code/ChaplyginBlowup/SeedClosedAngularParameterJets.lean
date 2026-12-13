import ChaplyginBlowup.ClosedParameterIntegral
import ChaplyginBlowup.ClosedSlabOrderedCalculus

/-! Commute the actual within derivatives of the physical parameters with
the angle integral on a closed slab. This applies to time words of any
length at both endpoints. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff Interval
namespace ChaplyginBlowup.Angle
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [ProperSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [ProperSpace X] [CompleteSpace E] in
theorem parameterWord_slice {S : Set X} (hU : UniqueDiffOn ℝ S) {F : X × ℝ → E}
    (hf : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ))) (l : List X) (θ : ℝ) :
    EqOn (orderedDerivativeWithin S l (fun y => F (y,θ))) (fun x =>
      orderedDerivativeWithin (S ×ˢ (univ : Set ℝ)) (l.map fun d => (d,0)) F (x,θ)) S := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons d l ih =>
    intro x hx
    let J := orderedDerivativeWithin (S ×ˢ (univ : Set ℝ)) (l.map fun v => (v,0)) F
    have hj := orderedDerivativeWithin_contDiffOn (hU.prod uniqueDiffOn_univ) hf (l.map fun v => (v,0))
    have hd := ((hj.differentiableOn (by simp) (x,θ) ⟨hx,mem_univ θ⟩).hasFDerivWithinAt).comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)).hasFDerivWithinAt
      (show MapsTo (fun y : X => (y,θ)) S (S ×ˢ (univ : Set ℝ)) from fun _ h => ⟨h,mem_univ θ⟩)
    change fderivWithin ℝ _ S x d = fderivWithin ℝ J _ (x,θ) (d,0)
    rw [fderivWithin_congr' ih hx]
    exact congrArg (fun A : X →L[ℝ] E => A d) (hd.fderivWithin (hU x hx))

theorem orderedDerivativeWithin_parameterInterval {S : Set X} (hs : IsClosed S)
    (hC : Convex ℝ S) (hU : UniqueDiffOn ℝ S) (a b : ℝ) {F : X × ℝ → E}
    (hf : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ))) (l : List X) {x : X} (hx : x ∈ S) :
    orderedDerivativeWithin S l (fun y => ∫ θ in a..b, F (y,θ)) x =
      ∫ θ in a..b, orderedDerivativeWithin S l (fun y => F (y,θ)) x := by
  let joint (l : List X) := orderedDerivativeWithin (S ×ˢ (univ : Set ℝ)) (l.map fun d => (d,0)) F
  have forward {a b : ℝ} (hab : a ≤ b) (l : List X) :
      EqOn (orderedDerivativeWithin S l (fun y => ∫ θ in a..b, F (y,θ)))
        (fun z => ∫ θ in a..b, joint l (z,θ)) S := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons e l ih =>
      intro z hz
      change fderivWithin ℝ _ S z e = _
      rw [fderivWithin_congr' ih hz]
      exact intervalIntegral_direction_within hC hU hab
        (orderedDerivativeWithin_contDiffOn (hU.prod uniqueDiffOn_univ) hf _) hz e
  have fixed {a b : ℝ} (hab : a ≤ b) :
      orderedDerivativeWithin S l (fun y => ∫ θ in a..b, F (y,θ)) x =
        ∫ θ in a..b, orderedDerivativeWithin S l (fun y => F (y,θ)) x := by
    rw [forward hab l hx]
    exact congrArg (fun g : ℝ → E => ∫ θ in a..b, g θ)
      (funext fun θ => (parameterWord_slice hU hf l θ hx).symm)
  rcases le_total a b with h | h
  · exact fixed h
  · let J (y : X) := ∫ θ in b..a, F (y,θ)
    let L := -(ContinuousLinearMap.id ℝ E)
    have hj : ContDiffOn ℝ ∞ J S := intervalIntegral_contDiffOn_product hs hC hU h hf
    have rev : (fun y => ∫ θ in a..b, F (y,θ)) = L ∘ J :=
      funext fun y => intervalIntegral.integral_symm b a
    rw [rev,orderedDerivativeWithin_map hU hj L l hx,Function.comp_apply]
    change -(orderedDerivativeWithin S l (fun y => ∫ θ in b..a, F (y,θ)) x) = _
    rw [fixed h,intervalIntegral.integral_symm,neg_neg]

theorem orderedDerivativeWithin_angleAverage {S : Set X} (hs : IsClosed S)
    (hC : Convex ℝ S) (hU : UniqueDiffOn ℝ S) {p : ℝ} (hp : 0 ≤ p) {F : X × ℝ → E}
    (hf : ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set ℝ))) (l : List X) {x : X} (hx : x ∈ S) :
    orderedDerivativeWithin S l (fun y => averageOf p (fun θ => F (y,θ))) x =
      averageOf p (fun θ => orderedDerivativeWithin S l (fun y => F (y,θ)) x) := by
  let L := p⁻¹ • ContinuousLinearMap.id ℝ E
  let J (y : X) := ∫ θ in 0..p, F (y,θ)
  have hJ : ContDiffOn ℝ ∞ J S := intervalIntegral_contDiffOn_product hs hC hU hp hf
  change orderedDerivativeWithin S l (L ∘ J) x = _
  rw [orderedDerivativeWithin_map hU hJ L l hx,Function.comp_apply]
  change p⁻¹ • orderedDerivativeWithin S l (fun y => ∫ θ in 0..p, F (y,θ)) x = _
  rw [orderedDerivativeWithin_parameterInterval hs hC hU 0 p hf l hx]
  rfl

end ChaplyginBlowup.Angle
