import ChaplyginBlowup.OrderedSpatialWordTimeProduct
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The gradient path is the actual spatial derivative of the background.
Taking its time derivative consumes one more actual spatial word. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 11000000 in
theorem orderedDerivative_fderiv_hasDerivWithinAt
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (x : Space)
    (V : ℝ → Space → E) (V₁ : Space → E)
    (hV : ∀ s ∈ I, ContDiff ℝ ∞ (V s)) (hV₁ : ContDiff ℝ ∞ V₁)
    (hD : ∀ w : List Space, HasDerivWithinAt
      (fun s => orderedDerivative w (V s) x) (orderedDerivative w V₁ x) I t)
    (w : List Space) :
    HasDerivWithinAt (fun s => orderedDerivative w (fderiv ℝ (V s)) x)
      (orderedDerivative w (fderiv ℝ V₁) x) I t := by
  let L (j : Fin 3) : E →L[ℝ] (Space →L[ℝ] E) :=
    smulRightL ℝ Space E (EuclideanSpace.proj j : Space →L[ℝ] ℝ)
  have hExact (f : Space → E) (hf : ContDiff ℝ ∞ f) :
      orderedDerivative w (fderiv ℝ f) x =
        ∑ j : Fin 3, L j (orderedDerivative (axis j::w) f x) := by
    let D := orderedDerivative w (fderiv ℝ f) x
    have hColumn (j : Fin 3) : D (axis j) = orderedDerivative (axis j::w) f x := by
      let C := ContinuousLinearMap.apply ℝ E (axis j)
      have hm := orderedDerivative_map isOpen_univ w C
        (hf.fderiv_right (m := ∞) (by simp)).contDiffOn (mem_univ x)
      change orderedDerivative w (directional (axis j) f) x = D (axis j) at hm
      exact hm.symm.trans (orderedDerivative_directional isOpen_univ w (axis j) hf.contDiffOn (mem_univ x))
    apply ContinuousLinearMap.ext
    intro y
    have hBasis : ∑ j : Fin 3, y j • axis j = y := by
      simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
    calc
      D y = D (∑ j : Fin 3, y j • axis j) := congrArg D hBasis.symm
      _ = ∑ j : Fin 3, y j • D (axis j) := by rw [map_sum]; simp only [map_smul]
      _ = _ := by simp only [hColumn,sum_apply]; rfl
  let f (s : ℝ) := ∑ j : Fin 3, L j (orderedDerivative (axis j::w) (V s) x)
  let g := ∑ j : Fin 3, L j (orderedDerivative (axis j::w) V₁ x)
  have hF : HasDerivWithinAt f g I t := by
    apply HasDerivWithinAt.fun_sum
    intro j _
    have hLj : HasFDerivAt (⇑(L j)) (L j) (orderedDerivative (axis j::w) (V t) x) :=
      (L j).hasFDerivAt
    exact hLj.comp_hasDerivWithinAt t (hD (axis j::w))
  rw [hExact V₁ hV₁]
  exact hF.congr (fun s hs => hExact (V s) (hV s hs)) (hExact (V t) (hV t ht))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 9500000 in
theorem orderedDerivative_prodMk_hasDerivWithinAt
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (x : Space)
    (U : ℝ → Space → E) (U₁ : Space → E) (V : ℝ → Space → F) (V₁ : Space → F)
    (hU : ∀ s ∈ I, ContDiff ℝ ∞ (U s)) (hU₁ : ContDiff ℝ ∞ U₁)
    (hV : ∀ s ∈ I, ContDiff ℝ ∞ (V s)) (hV₁ : ContDiff ℝ ∞ V₁) (w : List Space)
    (hUt : HasDerivWithinAt (fun s => orderedDerivative w (U s) x) (orderedDerivative w U₁ x) I t)
    (hVt : HasDerivWithinAt (fun s => orderedDerivative w (V s) x) (orderedDerivative w V₁ x) I t) :
    HasDerivWithinAt (fun s => orderedDerivative w (fun y => (U s y,V s y)) x)
      (orderedDerivative w (fun y => (U₁ y,V₁ y)) x) I t := by
  have he (u : Space → E) (v : Space → F) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
      orderedDerivative w (fun y => (u y,v y)) x = (orderedDerivative w u x,orderedDerivative w v x) := by
    have h : ContDiffOn ℝ ∞ (fun y : Space => (u y,v y)) univ := (hu.prodMk hv).contDiffOn
    apply Prod.ext
    · exact (orderedDerivative_map isOpen_univ w (fst ℝ E F) h (mem_univ x)).symm
    · exact (orderedDerivative_map isOpen_univ w (snd ℝ E F) h (mem_univ x)).symm
  rw [he U₁ V₁ hU₁ hV₁]
  exact (hUt.prodMk hVt).congr (fun s hs => he (U s) (V s) (hU s hs) (hV s hs))
    (he (U t) (V t) (hU t ht) (hV t ht))

end ChaplyginBlowup.Acoustic
