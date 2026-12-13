import ChaplyginBlowup.ScaledSlabSobolevWordTrace
import ChaplyginBlowup.ClosedSobolevRepresentativeTimeDerivative
import ChaplyginBlowup.FiniteSpatialSobolevContinuousTrace
import ChaplyginBlowup.LagrangianFlow

/-! In the original time interval the rate coordinate of the same
finite-order graph is the classical time derivative, also at the endpoints. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 14000000 in
theorem scaledSoundGraph_timeRate_ae_classical
    {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq) (b : ℕ) (hb : 3 ≤ b)
    (U : scaledSlabSobolevGraph E hT.le hf 2 b) (u : SpaceTime → E)
    (hd : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ u (t,x))
    (hu : ∀ t, (scaledSlabSobolevBaseTrace (E := E) hT.le hf 2 b U t : Space → E)
      =ᵐ[volume] (fun x => u (t,x))) :
    ∀ t, (scaledSlabSobolevWordTrace (E := E) hT.le hf 2 b 1 [] U t : Space → E)
      =ᵐ[volume] fun x => fderiv ℝ u (t,x) (1,0) := by
  let F (w : List Space) := scaledSlabSobolevWordTrace (E := E) hT.le hf 2 b 0 w U
  let G (w : List Space) := scaledSlabSobolevWordTrace (E := E) hT.le hf 2 b 1 w U
  have hF (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo 2 (fun w => F w t) := by
    intro w e hw
    exact scaledSlabSobolevWordTrace_weak hT.le hf 2 b U 0 t w e
      (by change w.length < b; omega)
  have hG (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo 2 (fun w => G w t) := by
    intro w e hw
    exact scaledSlabSobolevWordTrace_weak hT.le hf 2 b U 1 t w e
      (by change w.length < b-1; omega)
  obtain ⟨A,hA⟩ := exists_finiteSobolev_boundedSpatialTrace 2 F hF
  obtain ⟨B,hB⟩ := exists_finiteSobolev_boundedSpatialTrace 2 G hG
  have hU₀ : F [] = scaledSlabSobolevBaseTrace (E := E) hT.le hf 2 b U :=
    scaledSlabSobolevWordTrace_zero_nil hT.le hf 2 b U
  have hClass (t : Icc (0:ℝ) T) (x : Space) : A [] t x = u (t,x) := by
    have h := hA [] (by simp) t
    rw [hU₀] at h
    have hc : Continuous (fun y => u (t,y)) := continuous_iff_continuousAt.mpr fun y =>
      ((hd t y).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt)
    exact congrFun (Measure.eq_of_ae_eq (h.symm.trans (hu t)) (A [] t).continuous hc) x
  have hRate (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (traceExtension hT.le (F [])) (G [] t) (Icc 0 T) t :=
    scaledSlabSobolevWordTrace_hasDerivWithinAt hT.le hf 2 b U (0:Fin 2) [] (by simp) t
  intro t
  have hEq (x : Space) : B [] t x = fderiv ℝ u (t,x) (1,0) := by
    have h := hasDerivWithinAt_boundedSpatialRepresentative_of_closedTrace hT (F []) (G [])
      (A []) (B []) hRate (hA [] (by simp)) (hB [] (by simp)) t
    have h' := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) h
    change HasDerivWithinAt (fun s => A [] (projIcc 0 T hT.le s) x) (B [] t x) (Icc 0 T) t at h'
    have hOn (s : ℝ) (hs : s ∈ Icc 0 T) : u (s,x) = A [] (projIcc 0 T hT.le s) x := by
      rw [projIcc_of_mem hT.le hs]
      exact (hClass ⟨s,hs⟩ x).symm
    have h'' := h'.congr hOn (hOn t t.property)
    have hRateClass := (hasDerivAt_timeSlice (z := ((t:ℝ),x)) (hd t x)).hasDerivWithinAt (s := Icc 0 T)
    have hUnique := uniqueDiffOn_Icc hT (t:ℝ) t.property
    exact (h''.derivWithin hUnique).symm.trans (hRateClass.derivWithin hUnique)
  exact (hB [] (by simp) t).trans (Eventually.of_forall hEq)

end ChaplyginBlowup.Acoustic
