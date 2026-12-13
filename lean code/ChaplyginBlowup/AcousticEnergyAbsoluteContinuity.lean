import ChaplyginBlowup.AcousticEnergy
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! The original acoustic energy is absolutely continuous when its state
has the time primitives supplied by pure spatial regularization. -/

noncomputable section

open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace Interval

namespace ChaplyginBlowup.Acoustic

/-- At a fixed spatial point the acoustic energy is absolutely continuous
on the original closed time window. -/
theorem energy_absolutelyContinuousOnInterval {a b : ℝ} {c p : ℝ → ℝ} {v q : ℝ → Space}
    (hc : ContDiffOn ℝ 1 c [[a,b]]) (hc₀ : ∀ t ∈ [[a,b]], c t ≠ 0)
    (hv : ContDiffOn ℝ 1 v [[a,b]])
    (hp : AbsolutelyContinuousOnInterval p a b)
    (hq : ∀ i : Fin 3, AbsolutelyContinuousOnInterval (fun t => q t i) a b) :
    AbsolutelyContinuousOnInterval (fun t => energy (c t) (v t) (q t) (p t)) a b := by
  have hC : AbsolutelyContinuousOnInterval (fun t => (c t)⁻¹) a b :=
    (hc.inv hc₀).absolutelyContinuousOnInterval
  have hC₃ : AbsolutelyContinuousOnInterval (fun t => (c t)^3) a b :=
    (hc.pow 3).absolutelyContinuousOnInterval
  have hP₂ : AbsolutelyContinuousOnInterval (fun t => (p t)^2) a b := by
    simpa only [pow_two] using hp.fun_mul hp
  have hv' (i : Fin 3) : AbsolutelyContinuousOnInterval (fun t => v t i) a b := by
    have hComp : ContDiffOn ℝ 1 (fun t => v t i) [[a,b]] :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffOn.comp hv (mapsTo_univ _ _)
    exact hComp.absolutelyContinuousOnInterval
  have hQ₂ (i : Fin 3) : AbsolutelyContinuousOnInterval (fun t => (q t i)^2) a b := by
    simpa only [pow_two] using (hq i).fun_mul (hq i)
  have hQ : AbsolutelyContinuousOnInterval (fun t => ‖q t‖^2) a b := by
    simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    exact ((hQ₂ 0).fun_add (hQ₂ 1)).fun_add (hQ₂ 2)
  have hI : AbsolutelyContinuousOnInterval (fun t => ⟪v t,q t⟫) a b := by
    have hPair (i : Fin 3) : AbsolutelyContinuousOnInterval (fun t => v t i*q t i) a b :=
      (hv' i).fun_mul (hq i)
    simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
    exact ((hPair 0).fun_add (hPair 1)).fun_add (hPair 2)
  have h := ((hC.fun_mul hQ).fun_add (hC₃.fun_mul hP₂)).fun_sub ((hp.const_mul 2).fun_mul hI)
  exact h.const_mul (1/2)

end ChaplyginBlowup.Acoustic
