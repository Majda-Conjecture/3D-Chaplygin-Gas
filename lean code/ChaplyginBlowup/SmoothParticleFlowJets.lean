import ChaplyginBlowup.SmoothParticleFlowPaths
import ChaplyginBlowup.OpenAIGeometry.FinitePathTensors

/-! Differentiating the actual path integral gives the time derivative
of every spatial jet on the same closed time interval. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup

open TimeSobolev EulerContinuousTimeIntegral EulerFinitePathTensor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 10000000 in
theorem spatialPathIntegralJets_hasDerivWithinAt {Fibre : Type} [NormedAddCommGroup Fibre]
    [NormedSpace ℝ Fibre] [FiniteDimensional ℝ Fibre] {T : ℝ} (hT : 0 ≤ T)
    {P F : E → Trace T Fibre} (hP : ContDiff ℝ ∞ P) (hF : ContDiff ℝ ∞ F)
    {G : E → Fibre} (hG : ContDiff ℝ ∞ G)
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) (G x) +
      integral T hT (F x)) :
    let X (z : ℝ × E) := traceExtension hT (P z.2) z.1
    let Y (z : ℝ × E) := traceExtension hT (F z.2) z.1
    let J (n : ℕ) (z : ℝ × E) := iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2
    let D (n : ℕ) (z : ℝ × E) := iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2
    ∀ n, Continuous (J n) ∧ Continuous (D n) ∧
      ∀ t ∈ Icc 0 T, ∀ x : E, HasDerivWithinAt (fun s => J n (s,x)) (D n (t,x)) (Icc 0 T) t := by
  intro X Y J D n
  let j (x : E) : Trace T (E [×n]→L[ℝ] Fibre) := tensorPathMap n (iteratedFDeriv ℝ n P x)
  let f (x : E) : Trace T (E [×n]→L[ℝ] Fibre) := tensorPathMap n (iteratedFDeriv ℝ n F x)
  have hj (z : ℝ × E) : J n z = traceExtension hT (j z.2) z.1 :=
    (tensorPath_iteratedFDeriv P hP n z.2 (projIcc 0 T hT z.1)).symm
  have hf (z : ℝ × E) : D n z = traceExtension hT (f z.2) z.1 :=
    (tensorPath_iteratedFDeriv F hF n z.2 (projIcc 0 T hT z.1)).symm
  have hPn : ContDiff ℝ n P := contDiff_infty.mp hP n
  have hFn : ContDiff ℝ n F := contDiff_infty.mp hF n
  have hjc : Continuous j :=
    (tensorPathMap n).continuous.comp hPn.continuous_iteratedFDeriv'
  have hfc : Continuous f :=
    (tensorPathMap n).continuous.comp hFn.continuous_iteratedFDeriv'
  refine ⟨?_,?_,?_⟩
  · rw [show J n = (fun z => traceExtension hT (j z.2) z.1) from funext hj]
    change Continuous (fun z : ℝ × E => j z.2 (projIcc 0 T hT z.1))
    fun_prop
  · rw [show D n = (fun z => traceExtension hT (f z.2) z.1) from funext hf]
    change Continuous (fun z : ℝ × E => f z.2 (projIcc 0 T hT z.1))
    fun_prop
  · intro t ht x
    let K := ContinuousLinearMap.const ℝ (Icc (0:ℝ) T) (M := Fibre)
    let I := integral (E := Fibre) T hT
    let Q (x : E) := iteratedFDeriv ℝ n G x
    have hGn : ContDiff ℝ n G := contDiff_infty.mp hG n
    have hFamily : P = (K ∘ G)+(I ∘ F) := funext hEq
    have hSplit : j x =
        (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) (Q x) + integral T hT (f x) := by
      change tensorPathMap n (iteratedFDeriv ℝ n P x) = _
      rw [hFamily,iteratedFDeriv_add (K.contDiff.comp hGn) (I.contDiff.comp hFn)]
      rw [Pi.add_apply,map_add,I.iteratedFDeriv_comp_left hFn.contDiffAt le_rfl]
      rw [K.iteratedFDeriv_comp_left hGn.contDiffAt le_rfl,tensorPath_const,tensorPath_integral]
    have hPath := integral_hasDerivWithinAt T hT (f x) ⟨t,ht⟩
    change HasDerivWithinAt (traceExtension hT (integral T hT (f x)))
      (f x ⟨t,ht⟩) (Icc 0 T) t at hPath
    have hJpath : (fun s => J n (s,x)) = fun s => traceExtension hT (j x) s :=
      funext fun s => hj (s,x)
    rw [hJpath,hf (t,x),hSplit]
    change HasDerivWithinAt (fun s => Q x+traceExtension hT (integral T hT (f x)) s)
      (f x (projIcc 0 T hT t)) (Icc 0 T) t
    rw [projIcc_of_mem hT ht]
    exact hPath.const_add (Q x)

set_option maxHeartbeats 10000000 in
theorem particlePathSpatialJets_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) E E) {P : E → Trace T E}
    (hP : ContDiff ℝ ∞ P) {G : E → E} (hG : ContDiff ℝ ∞ G)
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) (G x) +
      integral T hT (A.superposition (P x))) :
    let X (z : ℝ × E) := traceExtension hT (P z.2) z.1
    let v (z : ℝ × E) := A.field (projIcc 0 T hT z.1) z.2
    let J (n : ℕ) (z : ℝ × E) := iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2
    let V (n : ℕ) (z : ℝ × E) := iteratedFDeriv ℝ n (fun x => v (z.1,X (z.1,x))) z.2
    ∀ n, Continuous (J n) ∧ Continuous (V n) ∧
      ∀ t ∈ Icc 0 T, ∀ x : E, HasDerivWithinAt (fun s => J n (s,x)) (V n (t,x)) (Icc 0 T) t := by
  intro X v J V
  exact spatialPathIntegralJets_hasDerivWithinAt hT hP (A.superposition_contDiff.comp hP) hG hEq

theorem particleFlowSpatialJets_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) E E) {P : E → Trace T E}
    (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT (A.superposition (P x))) :
    let X (z : ℝ × E) := traceExtension hT (P z.2) z.1
    let v (z : ℝ × E) := A.field (projIcc 0 T hT z.1) z.2
    let J (n : ℕ) (z : ℝ × E) := iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2
    let V (n : ℕ) (z : ℝ × E) := iteratedFDeriv ℝ n (fun x => v (z.1,X (z.1,x))) z.2
    ∀ n, Continuous (J n) ∧ Continuous (V n) ∧
      ∀ t ∈ Icc 0 T, ∀ x : E, HasDerivWithinAt (fun s => J n (s,x)) (V n (t,x)) (Icc 0 T) t :=
  particlePathSpatialJets_hasDerivWithinAt hT A hP contDiff_id hEq

end ChaplyginBlowup
