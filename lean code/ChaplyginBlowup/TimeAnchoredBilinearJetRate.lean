import ChaplyginBlowup.TimeAnchoredTraceJetRate
import ChaplyginBlowup.FrozenCoefficientJetEquation

/-! Differentiating the forward equation preserves its actual activation
value and leaves the positive-order coefficient terms in the forcing. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option maxHeartbeats 2100000 in
theorem closedTrace_iteratedFDerivWithin_of_anchored_bilinearRate
    {T : ℝ} (hT : 0 ≤ T) (s : Icc (0:ℝ) T) {S : Set D} (hS : UniqueDiffOn ℝ S)
    (B : V →L[ℝ] Trace T E →L[ℝ] Trace T E)
    (A : D → V) (a : D → E) (g W : D → Trace T E)
    (hA : ContDiffOn ℝ ∞ A S) (ha : ContDiffOn ℝ ∞ a S)
    (hg : ContDiffOn ℝ ∞ g S) (hW : ContDiffOn ℝ ∞ W S)
    (hInitial : ∀ y ∈ S, W y s = a y)
    (hRate : ∀ y ∈ S, ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT (W y)) ((B (A y) (W y)+g y) t) (Icc 0 T) (t:ℝ))
    {x : D} (hx : x ∈ S) (m : ℕ) (v : Fin m → D) :
    let Wm := iteratedFDerivWithin ℝ m W S x v
    let gm := iteratedFDerivWithin ℝ m (fun y => B (A y-A x) (W y)+g y) S x v
    Wm s = iteratedFDerivWithin ℝ m a S x v ∧
      ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT Wm)
        ((B (A x) Wm+gm) t) (Icc 0 T) (t:ℝ) := by
  let p (y : D) := B (A y) (W y)
  let R : D → Trace T E := p+g
  have hB := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := V) (F := Trace T E →L[ℝ] Trace T E) B
  have hp : ContDiffOn ℝ ∞ p S := (hB.comp_contDiffOn hA).clm_apply hW
  have hR : ContDiffOn ℝ ∞ R S := hp.add hg
  intro Wm gm
  have hJet := (closedTrace_iteratedFDerivWithin_of_anchoredRate (D := D) (E := E)
    hT s hS a W R ha hR hInitial hRate).2 x hx m v
  have hStep : iteratedFDerivWithin ℝ m R S x v = B (A x) Wm+gm :=
    iteratedFDerivWithin_bilinear_eq_frozen_add B hS hx hA hW hg m v
  exact ⟨hJet.1,fun t => (hJet.2 t).congr_deriv (congrArg (fun r : Trace T E => r t) hStep)⟩

end ChaplyginBlowup.TimeSobolev
