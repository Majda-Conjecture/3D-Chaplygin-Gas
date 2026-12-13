import ChaplyginBlowup.LinearPathParameters
import ChaplyginBlowup.TimeSobolevTrace

/-! Recover the Volterra solution from the actual time ODE and its
initial datum. This identifies a particle-path solution before estimating it. -/

noncomputable section

open Set ContinuousLinearMap

namespace ChaplyginBlowup

open TimeSobolev EulerContinuousTimeIntegral EulerContinuousPathCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem eq_linearPathSolution_of_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T)
    (B : Trace T (E →L[ℝ] E)) (F : Trace T E) (x : E) (U : Trace T E)
    (h₀ : U (leftEndpoint hT) = x)
    (hU : ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT U) (B t (U t)+F t) (Icc 0 T) t) :
    U = linearPathSolution hT B F x := by
  let I := Icc (0:ℝ) T
  let V := multiplier B U+F
  let A := integral T hT (E := E)
  have hW (t : I) : U t = x+A V t := by
    have h := eq_initial_add_integral T hT V (traceExtension hT U) hU t
    have hI₀ : projIcc 0 T hT (0:ℝ) = leftEndpoint hT := projIcc_of_mem hT ⟨le_rfl,hT⟩
    simpa only [traceExtension,projIcc_of_mem hT t.property,Subtype.coe_eta,hI₀,h₀] using h
  have hEq : pathVolterra hT B U =
      ContinuousLinearMap.const ℝ I x+A F := by
    ext t
    change U t-(A (multiplier B U)) t = x+(A F) t
    rw [hW t,show A V = A (multiplier B U)+A F from map_add A _ _,ContinuousMap.add_apply]
    abel
  obtain ⟨L,hL⟩ := exists_pathVolterraEquiv hT B
  change (L : Trace T E →L[ℝ] Trace T E) = pathVolterra hT B at hL
  change U = (pathVolterra hT B).inverse (ContinuousLinearMap.const ℝ I x+A F)
  rw [← hEq,← hL,inverse_equiv]
  exact (L.symm_apply_apply U).symm

end ChaplyginBlowup
