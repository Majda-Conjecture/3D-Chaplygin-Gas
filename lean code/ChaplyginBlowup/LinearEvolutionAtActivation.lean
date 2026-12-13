import ChaplyginBlowup.FlowTwoTimeDuhamel

/-! Start the forced path at the actual activation value, which can be
the terminal trace of a nonempty history or the prescribed value at zero. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Interval
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0:ℝ) T,E →L[ℝ] E)}

set_option maxHeartbeats 6200000 in
theorem exists_solution_with_value_at (U : Evolution T hT B)
    (f : C(Icc (0:ℝ) T,E)) (s : Icc (0:ℝ) T) (a : E) :
    ∃ W : Trace T E,
      W s = a ∧
      (∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W)
        (B t (W t)+f t) (Icc 0 T) t) ∧
      ∀ t : Icc (0:ℝ) T, W t = U.propagator t s a+
        ∫ u in (s:ℝ)..(t:ℝ), U.forward t (U.transformedForcing f u) := by
  let s₀ : Icc (0:ℝ) T := leftEndpoint hT
  let a' := U.backward s a - ∫ r in (0:ℝ)..(s:ℝ), U.transformedForcing f r
  let a₀ := U.forward s₀ a'
  let W := U.solution f a₀
  have hInv : U.backward s₀ a₀ = a' :=
    congrArg (fun P : E →L[ℝ] E => P a') (U.backward_forward s₀)
  have hs : W s = a := by
    change U.solutionReal f a₀ s = a
    rw [solutionReal]
    change extendPath T hT U.forward s
      (U.backward s₀ a₀+∫ r in (0:ℝ)..(s:ℝ), U.transformedForcing f r) = a
    rw [hInv,show a'+(∫ r in (0:ℝ)..(s:ℝ), U.transformedForcing f r) = U.backward s a
      from sub_add_cancel _ _]
    have h := congrArg (fun P : E →L[ℝ] E => P a) (U.forward_backward s)
    simpa only [extendPath,traceExtension,projIcc_of_mem hT s.property,comp_apply,id_apply,Subtype.eta] using h
  have hd (t : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension hT W)
      (B t (W t)+f t) (Icc 0 T) t := by
    have hx (s : ℝ) (hs : s ∈ Icc 0 T) : traceExtension hT W s = U.solutionReal f a₀ s := by
      change W (projIcc 0 T hT s) = _
      rw [projIcc_of_mem hT hs]
      rfl
    exact (U.solution_derivative f a₀ t).congr hx (hx t t.property)
  refine ⟨W,hs,hd,?_⟩
  intro t
  have he (u : Icc (0:ℝ) T) : traceExtension hT W u = W u := by
    change W (projIcc 0 T hT u) = _
    rw [projIcc_of_mem hT u.property]
  have hdd (u : Icc (0:ℝ) T) := hd u
  have hh (u : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension hT W)
      (B u (traceExtension hT W u)+f u) (Icc 0 T) u := by rw [he]; exact hdd u
  simpa only [he,hs] using U.path_duhamel_between f (traceExtension hT W) hh s t

end EulerLinearDuhamel.Evolution
