import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A spatially varying time-independent linear map commutes with time
differentiation of every genuine spatial Leibniz word. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 14000000 in
theorem orderedDerivative_clm_apply_fixed_hasDerivWithinAt
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (x : Space)
    (A : Space → E →L[ℝ] F) (V : ℝ → Space → E) (V₁ : Space → E)
    (hA : ContDiff ℝ ∞ A) (hV : ∀ s ∈ I, ContDiff ℝ ∞ (V s)) (hV₁ : ContDiff ℝ ∞ V₁)
    (hD : ∀ w : List Space, HasDerivWithinAt
      (fun s => orderedDerivative w (V s) x) (orderedDerivative w V₁ x) I t)
    (w : List Space) :
    HasDerivWithinAt (fun s => orderedDerivative w (fun y => A y (V s y)) x)
      (orderedDerivative w (fun y => A y (V₁ y)) x) I t := by
  let f (p : List Space × List Space) (s : ℝ) :=
    orderedDerivative p.1 A x (orderedDerivative p.2 (V s) x)
  let g (p : List Space × List Space) :=
    orderedDerivative p.1 A x (orderedDerivative p.2 V₁ x)
  have hTerm (p : List Space × List Space) : HasDerivWithinAt (f p) (g p) I t := by
    let L := orderedDerivative p.1 A x
    have hL : HasFDerivAt (⇑L) L (orderedDerivative p.2 (V t) x) := L.hasFDerivAt
    exact hL.comp_hasDerivWithinAt t (hD p.2)
  have hSum (s : List (List Space × List Space)) :
      HasDerivWithinAt (fun r => (s.map fun p => f p r).sum) (s.map g).sum I t := by
    induction s with
    | nil => simpa only [List.map_nil,List.sum_nil] using hasDerivWithinAt_const t I (0:F)
    | cons p s ih =>
      simpa only [List.map_cons,List.sum_cons,Pi.add_def] using (hTerm p).add ih
  have hRewrite (s : ℝ) (hs : s ∈ I) :
      orderedDerivative w (fun y => A y (V s y)) x =
        ((derivativePartitions w).map (fun p => f p s)).sum :=
    orderedDerivative_clm_apply isOpen_univ w hA.contDiffOn (hV s hs).contDiffOn (mem_univ x)
  have h₁ : orderedDerivative w (fun y => A y (V₁ y)) x =
      ((derivativePartitions w).map g).sum :=
    orderedDerivative_clm_apply isOpen_univ w hA.contDiffOn hV₁.contDiffOn (mem_univ x)
  rw [h₁]
  exact (hSum (derivativePartitions w)).congr hRewrite (hRewrite t ht)

end ChaplyginBlowup.Acoustic
