import ChaplyginBlowup.TransverseNormalizedHomogeneousPath
import ChaplyginBlowup.TimeTraceBilinearApplication

/-! The normalized forced solution gives the same physical tangent
amplitude and restores the original force on the whole closed slab. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 5300000 in
theorem normalizedForcedPath_hasDerivWithinAt
    {S : Set ℝ} {t : ℝ} (Q : ℝ → E →L[ℝ] Space) (A : Space →L[ℝ] Space)
    (m f : Space) (w : ℝ → E) (hQ : HasDerivWithinAt Q (A.comp (Q t)) S t)
    (hm : m ≠ 0) (hRange : range (Q t) = {x : Space | ⟪m,x⟫ = 0})
    (hf : ⟪m,f⟫ = 0) (hUnit : IsUnit (gramOperator (Q t)))
    (hw : let P := (Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint
      HasDerivWithinAt w (-(2:ℝ) • P (A (Q t (w t)))+P f) S t) :
    let u (r : ℝ) := Q r (w r)
    ⟪m,u t⟫ = 0 ∧ HasDerivWithinAt u (amplitudeRhs A m (u t)+f) S t := by
  intro u
  have hU : ⟪m,u t⟫ = 0 := by
    have h : u t ∈ range (Q t) := ⟨w t,rfl⟩
    rw [hRange] at h
    exact h
  have hProj : gramProjection (Q t) f = f := by
    have hF : f ∈ range (Q t) := by rw [hRange]; exact hf
    obtain ⟨v,rfl⟩ := hF
    exact gramProjection_eq_self_of_range (Q t) hUnit v
  refine ⟨hU,?_⟩
  have h := hQ.clm_apply hw
  let P := (Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint
  change HasDerivWithinAt u (A (u t)+Q t (-(2:ℝ) • P (A (u t))+P f)) S t at h
  change Q t (P f) = f at hProj
  have hProjAu : Q t (P (A (u t))) = gramProjection (Q t) (A (u t)) := rfl
  rw [map_add,map_smul,hProj,hProjAu,
    gramProjection_eq_sub_normal (Q t) hUnit m hm hRange] at h
  apply h.congr_deriv
  simp only [amplitudeRhs,smul_sub,smul_smul,mul_div_assoc]
  module

set_option maxHeartbeats 6700000 in
theorem transversePhysicalTrace_hasDerivWithinAt_of_normalizedRate {T : ℝ} (hT : 0 ≤ T)
    (Q Q₁ : Trace T (E →L[ℝ] Space)) (A : Trace T (Space →L[ℝ] Space))
    (m f : Trace T Space) (W : Trace T E) (t : Icc (0:ℝ) T)
    (hQ : HasDerivWithinAt (traceExtension hT Q) (Q₁ t) (Icc 0 T) (t:ℝ))
    (hQ₁ : Q₁ t = (A t).comp (Q t))
    (hm : m t ≠ 0) (hRange : range (Q t) = {x : Space | ⟪m t,x⟫ = 0})
    (hf : ⟪m t,f t⟫ = 0) (hUnit : IsUnit (gramOperator (Q t)))
    (hW : let P := (Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint
      HasDerivWithinAt (traceExtension hT W) ((-(2:ℝ) • P.comp (Q₁ t)) (W t)+P (f t))
        (Icc 0 T) (t:ℝ)) :
    let K := traceClmApply T Q W
    ⟪m t,K t⟫ = 0 ∧ HasDerivWithinAt (traceExtension hT K)
      (amplitudeRhs (A t) (m t) (K t)+f t) (Icc 0 T) (t:ℝ) := by
  intro K
  let q := traceExtension hT Q
  let w := traceExtension hT W
  have hEvalQ : q t = Q t := by simp only [q,traceExtension,projIcc_of_mem hT t.property]
  have hEvalW : w t = W t := by simp only [w,traceExtension,projIcc_of_mem hT t.property]
  have hQ' : HasDerivWithinAt q ((A t).comp (q t)) (Icc 0 T) (t:ℝ) := by
    rw [hEvalQ,← hQ₁]
    exact hQ
  have hW' : let P := (Ring.inverse (gramOperator (q t))).comp (q t).adjoint
      HasDerivWithinAt w (-(2:ℝ) • P (A t (q t (w t)))+P (f t)) (Icc 0 T) (t:ℝ) := by
    simp only [hEvalQ,hEvalW]
    simpa only [hQ₁,smul_apply,comp_apply] using hW
  have h := normalizedForcedPath_hasDerivWithinAt q (A t) (m t) (f t) w hQ' hm
    (hEvalQ.symm ▸ hRange) hf (hEvalQ.symm ▸ hUnit) hW'
  have hK : traceExtension hT K = fun r => q r (w r) := by
    funext r
    exact traceClmApply_apply Q W (projIcc 0 T hT r)
  rw [hK,traceClmApply_apply]
  simpa only [hEvalQ,hEvalW] using h

end ChaplyginBlowup.Ray
