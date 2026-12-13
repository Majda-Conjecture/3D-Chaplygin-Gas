import ChaplyginBlowup.Equation
import ChaplyginBlowup.SmoothParticleJacobian
import ChaplyginBlowup.OpenAIGeometry.LinearDuhamel
import Mathlib.Topology.ContinuousMap.Units

/-! The inverse-transpose normal is a smooth family of paths in the
particle label. Its time equation follows by differentiating the
inverse of the actual flow Jacobian on the closed slab.

The inverse evolution is reused from OpenAIGeometry.LinearDuhamel. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev

set_option maxHeartbeats 13500000 in
theorem exists_closedParticle_normalPaths {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      EulerContinuousTimeIntegral.integral T hT (A.superposition (P x)))
    {m₀ : Space} (hm₀ : m₀ ≠ 0) :
    let I := Icc (0:ℝ) T
    ∃ (M : Space → Trace T (Space →L[ℝ] Space)) (m : Space → Trace T Space),
      ContDiff ℝ ∞ M ∧ ContDiff ℝ ∞ m ∧
      (∀ a, m a (leftEndpoint hT) = m₀) ∧
      ∀ a (t : I),
        M a t = fderiv ℝ (A.field t : Space → Space) (P a t) ∧
        m a t = (Ring.inverse (fderiv ℝ (fun x => P x t) a)).adjoint m₀ ∧
        m a t ≠ 0 ∧ HasDerivWithinAt (traceExtension hT (m a))
          (-((M a t).adjoint (m a t))) I t := by
  intro I
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨J,M,hJ,hM,hRep⟩ := exists_smoothParticle_jacobian_paths A hP
  have hDer (a : Space) (t : I) : HasDerivWithinAt (traceExtension hT (J a))
      ((M a t).comp (J a t)) I t := by
    have hX (s : I) : (fun x => traceExtension hT (P x) s) = fun x => P x s := by
      funext x
      simp only [traceExtension,projIcc_of_mem hT s.property,Subtype.coe_eta]
    have hJs : EqOn (traceExtension hT (J a))
        (fun s => fderiv ℝ (fun x => traceExtension hT (P x) s) a) I := by
      intro s hs
      let u : I := ⟨s,hs⟩
      have he : projIcc 0 T hT s = u := projIcc_of_mem hT hs
      change J a (projIcc 0 T hT s) = _
      rw [he,(hRep a u).1,← hX u]
    have h := (smoothParticle_jacobian_evolution hT A hP hEq a).2.1 t t.property
    have hMrep : fderiv ℝ (fun x => A.field (projIcc 0 T hT t) x)
        (traceExtension hT (P a) t) = M a t := by
      simp only [projIcc_of_mem hT t.property,traceExtension,Subtype.coe_eta,(hRep a t).2]
    change HasDerivWithinAt (fun s => fderiv ℝ (fun x => traceExtension hT (P x) s) a)
      ((fderiv ℝ (fun x => A.field (projIcc 0 T hT t) x) (traceExtension hT (P a) t)).comp
        (fderiv ℝ (fun x => traceExtension hT (P x) t) a)) I t at h
    have he : fderiv ℝ (fun x => traceExtension hT (P x) t) a = J a t := by
      rw [hX t]
      exact (hRep a t).1.symm
    rw [hMrep,he] at h
    exact h.congr_of_mem (fun s hs => hJs hs) t.property
  have hUnitAt (a : Space) (t : I) : IsUnit (J a t) := by
    obtain ⟨L,hL⟩ := (smoothParticle_jacobian_evolution hT A hP hEq a).2.2 t t.property
    have he : (fun x => traceExtension hT (P x) t) = fun x => P x t := by
      funext x
      simp only [traceExtension,projIcc_of_mem hT t.property,Subtype.coe_eta]
    change (L : Space →L[ℝ] Space) = fderiv ℝ (fun x => traceExtension hT (P x) t) a at hL
    rw [he,← (hRep a t).1] at hL
    exact ⟨L.toUnit,hL⟩
  have hUnit (a : Space) : IsUnit (J a) :=
    (ContinuousMap.isUnit_iff_forall_isUnit (J a)).mpr (hUnitAt a)
  let G (a : Space) := Ring.inverse (J a)
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.mpr fun a => by
    obtain ⟨u,hu⟩ := hUnit a
    have hAt : ContDiffAt ℝ ∞ (Ring.inverse : Trace T (Space →L[ℝ] Space) → Trace T (Space →L[ℝ] Space)) (J a) := by
      rw [← hu]
      exact contDiffAt_ringInverse (R := Trace T (Space →L[ℝ] Space)) ℝ u
    exact hAt.comp a hJ.contDiffAt
  have hJG (a : Space) (t : I) : (J a t).comp (G a t) = ContinuousLinearMap.id ℝ Space :=
    congrArg (fun H : Trace T (Space →L[ℝ] Space) => H t) (Ring.mul_inverse_cancel _ (hUnit a))
  have hGJ (a : Space) (t : I) : (G a t).comp (J a t) = ContinuousLinearMap.id ℝ Space :=
    congrArg (fun H : Trace T (Space →L[ℝ] Space) => H t) (Ring.inverse_mul_cancel _ (hUnit a))
  let U (a : Space) : EulerLinearDuhamel.Evolution T hT (M a) :=
    ⟨J a,G a,hJG a,hGJ a,hDer a⟩
  let L := (ContinuousLinearMap.apply ℝ Space m₀).comp
    (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  let m := (L.compLeftContinuous ℝ I) ∘ G
  refine ⟨M,m,hM,(L.compLeftContinuous ℝ I).contDiff.comp hG,?_,?_⟩
  · intro a
    let t := leftEndpoint hT
    have hJ₀ : J a t = ContinuousLinearMap.id ℝ Space := by
      have h := (smoothParticle_jacobian_evolution hT A hP hEq a).1
      have ht : projIcc 0 T hT (0:ℝ) = t := projIcc_of_mem hT t.property
      change fderiv ℝ (fun x => P x (projIcc 0 T hT 0)) a = _ at h
      rw [ht] at h
      exact (hRep a t).1.trans h
    have h := hGJ a t
    rw [hJ₀,comp_id] at h
    change (G a t).adjoint m₀ = m₀
    rw [h,adjoint_id,id_apply]
  · intro a t
    have hGi : G a t = Ring.inverse (J a t) := (U a).backward_eq_inverse t
    refine ⟨(hRep a t).2,?_,?_,?_⟩
    · change (G a t).adjoint m₀ = _
      rw [hGi,(hRep a t).1]
    · intro h
      have he := congrArg (fun F : Space →L[ℝ] Space => F.adjoint m₀) (hGJ a t)
      change (G a t).adjoint m₀ = 0 at h
      rw [adjoint_comp,comp_apply,h,map_zero,adjoint_id,id_apply] at he
      exact hm₀ he.symm
    · have h := L.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) ((U a).backward_derivative t)
      change HasDerivWithinAt (traceExtension hT (m a))
        ((-((G a t).comp (M a t))).adjoint m₀) I t at h
      have hm : m a t = (G a t).adjoint m₀ := rfl
      rw [hm]
      simpa only [map_neg,neg_apply,adjoint_comp,comp_apply] using h

end ChaplyginBlowup.Ray
