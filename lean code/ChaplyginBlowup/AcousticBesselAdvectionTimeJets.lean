import ChaplyginBlowup.ComplexCoefficientTimeJets

/-! Ordered time-slice derivatives for the finite sum of velocity
coefficient products in the Bessel advection commutators. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open Acoustic TimeSobolev

theorem spatialCoefficientJet_contDiff {f : Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (I : List (Fin 3)) : ContDiff ℝ ∞ (spatialCoefficientJet I f) := by
  induction I generalizing f with
  | nil => exact hf
  | cons i I ih =>
    exact ih ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

set_option maxHeartbeats 13000000 in
theorem exists_besselAdvectionProduct_timeJets {T : ℝ} (m : ℕ)
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
    (hvSmooth : ∀ t j, ContDiff ℝ ∞ (v t j))
    (I : List (Fin 3)) (hI : I.length ≤ 3)
    (b : Fin 3 → List Space → ℝ)
    (hb : ∀ j t l x, ‖orderedDerivative l (spatialCoefficientJet I (v t j)) x‖ ≤ b j l)
    (hMeas : ∀ j l,
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (spatialCoefficientJet I (v z.1 j)) z.2)
        ((timeMeasure T).prod (volume : Measure Space)))
    (U : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hU : ∀ j, HasTimeL2SpatialWeakDerivativesTo m (U j)) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = besselAdvectionProductL2 (v t) (hv t) I hI (fun j => U j [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo m V := by
  choose P _ hP₀ hP using fun j => exists_complexCoefficient_timeJets m
    (fun t => spatialCoefficientJet I (v t j)) (fun t => spatialCoefficientJet_contDiff (hvSmooth t j) I)
    (b j) (hb j) (hMeas j) (U j) (hU j)
  let V (l : List Space) := ∑ j,P j l
  refine ⟨V,?_,HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ P (fun j _ => hP j)⟩
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => P j []),ae_all_iff.mpr hP₀] with t ht hp
  rw [show V [] t = ∑ j,P j [] t from ht,besselAdvectionProductL2]
  exact Finset.sum_congr rfl fun j _ => hp j

end ChaplyginBlowup.Sobolev
