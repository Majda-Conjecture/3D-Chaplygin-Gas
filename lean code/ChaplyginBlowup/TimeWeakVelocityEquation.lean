import ChaplyginBlowup.TimeGramRecovery
import ChaplyginBlowup.TimeProjectedMomentum
import ChaplyginBlowup.GramVelocityEquation

/-! The normalised velocity remainder and derivative from the two-source weak tests. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Variational

open TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 1250000 in
/-- An actual projected weak equation on the fixed domain gives a continuous
velocity remainder with its derivative expressed through the moving projection. -/
theorem exists_gramVelocity_of_weak {T : ℝ} (hT : 0 < T)
    (U : ℝ → E →L[ℝ] F) (D : ℝ → F →L[ℝ] F)
    (hU : ContinuousOn U (Icc 0 T)) (hD : ContinuousOn D (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt U ((D t).comp (U t)) t)
    (hG : ∀ t ∈ Icc 0 T, IsUnit (gramOperator (U t))) (M : TimeL2 T E →L[ℝ] TimeL2 T F)
    (hM : ∀ q : TimeL2 T E, (M q : ℝ → F) =ᵐ[timeMeasure T] fun t => U t (q t))
    (q : TimeL2 T E) (g₁ f : TimeL2 T F)
    (hEq : ∀ w : Graph T E, w ∈ H10 (E := E) T →
      ⟪M q - g₁, M w.snd⟫ + ⟪f, M w.fst⟫ = 0) :
    ∃ w : H1 (E := F) T,
      ∀ᵐ t ∂timeMeasure T,
        let P := gramProjection (U t)
        let r := M q t - P (g₁ t)
        (w : Graph T F).fst t = r ∧
        (w : Graph T F).snd t = D t r + P (f t - (D t).adjoint r - D t r) := by
  let p₀ := M.adjoint (M q - g₁)
  let p₁ := M.adjoint f
  let p : H1 (E := E) T := ⟨WithLp.toLp 2 (p₀,p₁), projectedMomentum_mem_H1 hT M (M q - g₁) f hEq⟩
  obtain ⟨w, hValue, hDerivative⟩ :=
    exists_gramVelocity_timeGraph hT U (fun t => (D t).comp (U t)) hU (hD.clm_comp hU) hd hG p
  have hp₀ := timeOperator_action_adjoint_ae U hU M hM (M q - g₁)
  have hp₁ := timeOperator_action_adjoint_ae U hU M hM f
  refine ⟨w, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hValue, hDerivative, hp₀, hp₁,
    Lp.coeFn_sub (M q) g₁, hM q] with t ht hv hd' hpt hpD hSub hmq
  let C := U t
  let L := D t
  let P := gramProjection C
  let r := M q t - P (g₁ t)
  have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  have hUnit := hG t ht'
  change p₀ t = C.adjoint ((M q - g₁) t) at hpt
  change p₁ t = C.adjoint (f t) at hpD
  change (M q - g₁) t = M q t - g₁ t at hSub
  have hR : gramVelocityMap C (p₀ t) = r := by
    rw [hpt, hSub]
    change gramVelocityMap C (C.adjoint (M q t - g₁ t)) = M q t - P (g₁ t)
    rw [hmq]
    exact gramVelocityMap_remainder C hUnit (q t) (g₁ t)
  change (w : Graph T F).fst t = gramVelocityMap C (p₀ t) at hv
  refine ⟨hv.trans hR, ?_⟩
  let C' := L.comp C
  let G' := C'.adjoint.comp C + C.adjoint.comp C'
  let R := Ring.inverse (gramOperator C)
  change (w : Graph T F).snd t =
    (C'.comp R - C.comp (R * G' * R)) (p₀ t) + gramVelocityMap C (p₁ t) at hd'
  rw [hpD] at hd'
  change (w : Graph T F).snd t = L r + P (f t - L.adjoint r - L r)
  have hForcing := gramVelocity_derivative_from_projection C L (p₀ t) (f t)
  dsimp only at hForcing
  rw [hForcing, hR] at hd'
  exact hd'

end ChaplyginBlowup.Variational
