import ChaplyginBlowup.Ray

/-! Reconstruct the moving-plane displacement directly from a ray amplitude. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

theorem displacement_tangent_of_amplitude {T : ℝ}
    {M : ℝ → Space →L[ℝ] Space} {m u η : ℝ → Space}
    (hη₀ : η 0 = 0) (hu₀ : ⟪m 0,u 0⟫ = 0)
    (hn : ∀ t ∈ Icc 0 T, m t ≠ 0)
    (hm : ∀ t ∈ Icc 0 T, HasDerivAt m (-((M t).adjoint (m t))) t)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t)
    (hη : ∀ t ∈ Icc 0 T, HasDerivAt η (M t (η t)+u t) t) :
    ∀ t ∈ Icc 0 T, ⟪m t,η t⟫ = 0 := by
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) : ⟪m t,u t⟫ = 0 :=
    (inner_constant M m u hn (fun s hs => (hm s hs).hasDerivWithinAt)
      (fun s hs => (hu s hs).hasDerivWithinAt) ht).trans hu₀
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => ⟪m s,η s⟫) 0 t := by
    apply ((hm t ht).inner ℝ (hη t ht)).congr_deriv
    rw [inner_add_right,inner_neg_left,adjoint_inner_left,hU t ht]
    abel
  intro t ht
  have he := constant_of_has_deriv_right_zero
    (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hD s (mem_Icc_of_Ico hs)).hasDerivWithinAt) t ht
  simpa only [hη₀,inner_zero_right] using he

theorem displacement_secondDeriv_of_amplitude {t : ℝ}
    {M H : ℝ → Space →L[ℝ] Space} {m u η : ℝ → Space}
    (hM : HasDerivAt M (-(H t + (M t).comp (M t))) t)
    (hu : HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t)
    (hη : HasDerivAt η (M t (η t)+u t) t) :
    HasDerivAt (fun s => M s (η s)+u s)
      (-(H t (η t)) + (2 * ⟪m t,M t (u t)⟫ / ‖m t‖^2) • m t) t := by
  apply ((hM.clm_apply hη).add hu).congr_deriv
  simp only [amplitudeRhs,neg_apply,add_apply,comp_apply,map_add]
  abel

end ChaplyginBlowup.Ray
