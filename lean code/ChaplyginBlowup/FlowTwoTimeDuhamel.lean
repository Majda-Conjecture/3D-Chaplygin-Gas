import ChaplyginBlowup.OpenAIGeometry.LinearDuhamel

/-! Duhamel between any two times, including the backward direction.
This extends the initial-time identity already ported from OpenAI's
Euler/LinearDuhamel.lean at revision f9e8bc5. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped Interval

namespace EulerLinearDuhamel.Evolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0:ℝ) T,E →L[ℝ] E)}

set_option maxHeartbeats 6000000 in
theorem path_duhamel_between (U : Evolution T hT B) (f : C(Icc (0:ℝ) T,E))
    (a : ℝ → E) (ha : ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt a (B t (a t)+f t) (Icc (0:ℝ) T) t)
    (s t : Icc (0:ℝ) T) :
    a t = U.propagator t s (a s) +
      ∫ r in (s:ℝ)..(t:ℝ), U.forward t (U.transformedForcing f r) := by
  let H := U.transformedForcing f
  let P := U.propagator t s
  have hH : Continuous H := U.transformedForcing_continuous f
  have hP (e : E) : P (U.forward s e) = U.forward t e := by
    have h := congrArg (fun L : E →L[ℝ] E => L e) (U.backward_forward s)
    change U.backward s (U.forward s e) = e at h
    change U.forward t (U.backward s (U.forward s e)) = _
    rw [h]
  have hInitial : P (U.propagator s ⟨0,le_rfl,hT⟩ (a 0)) =
      U.propagator t ⟨0,le_rfl,hT⟩ (a 0) := hP _
  have hInt : P (∫ r in (0:ℝ)..(s:ℝ), U.forward s (H r)) =
      ∫ r in (0:ℝ)..(s:ℝ), U.forward t (H r) := by
    have hFs : Continuous (fun r : ℝ => U.forward s (H r)) := (U.forward s).continuous.comp hH
    calc
      _ = ∫ r in (0:ℝ)..(s:ℝ), P (U.forward s (H r)) :=
        (P.intervalIntegral_comp_comm (hFs.intervalIntegrable (0:ℝ) (s:ℝ))).symm
      _ = _ := intervalIntegral.integral_congr (fun r _ => hP (H r))
  rw [U.solution_unique f (a 0) a ha rfl t,U.solution_unique f (a 0) a ha rfl s,
    U.solution_duhamel,U.solution_duhamel]
  change U.propagator t ⟨0,le_rfl,hT⟩ (a 0) + (∫ r in (0:ℝ)..(t:ℝ), U.forward t (H r)) =
    P (U.propagator s ⟨0,le_rfl,hT⟩ (a 0) + (∫ r in (0:ℝ)..(s:ℝ), U.forward s (H r))) +
      ∫ r in (s:ℝ)..(t:ℝ), U.forward t (H r)
  rw [map_add,hInitial,hInt,add_assoc]
  have hFt : Continuous (fun r : ℝ => U.forward t (H r)) := (U.forward t).continuous.comp hH
  have hAdjacent : (∫ r in (0:ℝ)..(s:ℝ), U.forward t (H r)) +
      (∫ r in (s:ℝ)..(t:ℝ), U.forward t (H r)) =
      ∫ r in (0:ℝ)..(t:ℝ), U.forward t (H r) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hFt.intervalIntegrable (0:ℝ) (s:ℝ)) (hFt.intervalIntegrable (s:ℝ) (t:ℝ))
  rw [hAdjacent]

end EulerLinearDuhamel.Evolution
