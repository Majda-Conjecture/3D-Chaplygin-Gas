import ChaplyginBlowup.LinearEvolutionPropagatorTrace

/-! The difference of two homogeneous columns with the same initial datum
is driven by the generator difference on the second column. -/

noncomputable section

open Set ContinuousLinearMap

namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A label difference estimate for two actual evolutions sharing the
same relative propagation weight. The cost is linear in the generator
difference and in the elapsed time. -/
theorem homogeneous_column_sub_le
    {T : ℝ} {hT : 0 ≤ T} {B B' : Trace T (E →L[ℝ] E)}
    (U : Evolution T hT B) (U' : Evolution T hT B')
    (a₀ : E) (g : Trace T ℝ) (hg : ∀ t, 0 < g t) (h0 : g (leftEndpoint hT) = 1)
    {C e : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e)
    (hU : ∀ (s t : Icc (0:ℝ) T), s ≤ t → ‖U.propagator t s‖ ≤ C*g t/g s)
    (hU' : ∀ (s t : Icc (0:ℝ) T), s ≤ t → ‖U'.propagator t s‖ ≤ C*g t/g s)
    (hB : ∀ t, ‖B' t-B t‖ ≤ e) (t : Icc (0:ℝ) T) :
    ‖U'.propagator t (leftEndpoint hT) a₀-U.propagator t (leftEndpoint hT) a₀‖ ≤
      C^2*g t*(t:ℝ)*e*‖a₀‖ := by
  let s₀ := leftEndpoint hT
  let w := U.propagatorTrace s₀ a₀
  let w' := U'.propagatorTrace s₀ a₀
  let f : Trace T E :=
    ⟨fun s => (B' s-B s) (w' s),(B'.continuous.sub B.continuous).clm_apply w'.continuous⟩
  let a (s : ℝ) := traceExtension hT w' s-traceExtension hT w s
  have hRead (s : Icc (0:ℝ) T) : a s = w' s-w s := by
    simp only [a,traceExtension,projIcc_of_mem hT s.property,Subtype.coe_eta]
  have hRate (s : Icc (0:ℝ) T) :
      HasDerivWithinAt a (B s (a s)+f s) (Icc 0 T) (s:ℝ) := by
    have h := (U'.propagatorTrace_hasDerivWithinAt s₀ s a₀).sub
      (U.propagatorTrace_hasDerivWithinAt s₀ s a₀)
    change HasDerivWithinAt a (B' s (w' s)-B s (w s)) (Icc 0 T) (s:ℝ) at h
    have hEq : B' s (w' s)-B s (w s) = B s (a s)+f s := by
      rw [hRead]
      change _ = B s (w' s-w s)+(B' s-B s) (w' s)
      simp only [map_sub,sub_apply]
      abel
    exact hEq ▸ h
  have ha0 : a 0 = 0 := by
    change a (s₀:ℝ) = 0
    rw [hRead]
    simp only [w,w',propagatorTrace_apply,propagator_self,id_apply,sub_self]
  have hf (s : Icc (0:ℝ) T) : ‖f s‖ ≤ (C*e*‖a₀‖)*g s := by
    have hs₀ : s₀ ≤ s := s.property.1
    have hw : ‖w' s‖ ≤ (C*g s)*‖a₀‖ := by
      exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (by simpa only [s₀,h0,div_one] using hU' s₀ s hs₀) (norm_nonneg _))
    calc
      _ ≤ ‖B' s-B s‖ * ‖w' s‖ := le_opNorm _ _
      _ ≤ e*((C*g s)*‖a₀‖) := mul_le_mul (hB s) hw (norm_nonneg _) he
      _ = _ := by ring
  have hNorm := U.solution_profile_bound f (0:E) g hg h0 C (C*e*‖a₀‖) hC
    (fun r s hrs => hU s r hrs) hf t
  rw [← U.solution_unique f (0:E) a hRate ha0 t,hRead] at hNorm
  calc
    _ ≤ C*g t*(‖(0:E)‖+(t:ℝ)*(C*e*‖a₀‖)) := hNorm
    _ = _ := by rw [norm_zero]; ring

end EulerLinearDuhamel.Evolution
