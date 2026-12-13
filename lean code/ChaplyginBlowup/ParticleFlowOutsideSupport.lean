import ChaplyginBlowup.FlowTransportedPhaseJoint

/-! A velocity supported in a fixed ball leaves exterior particles and
their phase gradient unchanged. -/

noncomputable section

open Set Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff NNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

theorem particleFlow_and_normal_eq_outside_support {T R : ℝ}
    {L : ℝ≥0} {v X Y : SpaceTime → Space} {φ : SpaceTime → ℝ} (m₀ : Space)
    (hLip : ∀ t ∈ Icc 0 T, LipschitzWith L (fun x => v (t,x)))
    (hXc : ContDiffOn ℝ ∞ X (Icc 0 T ×ˢ (univ : Set Space)))
    (hX₀ : ∀ a, X (0,a) = a)
    (hXY : ∀ t a, Y (t,X (t,a)) = a)
    (hXV : ∀ t ∈ Icc 0 T, ∀ a, HasDerivWithinAt (fun s => X (s,a))
      (v (t,X (t,a))) (Icc 0 T) t)
    (hφ : ∀ t a, φ (t,X (t,a)) = ⟪m₀,a⟫_ℝ)
    (hOff : ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → v (t,x) = 0) :
    ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ →
      X (t,x) = x ∧ Y (t,x) = x ∧ gradient (fun y => φ (t,y)) x = m₀ := by
  have hStationary (a : Space) (ha : R < ‖a‖) :
      EqOn (fun t => X (t,a)) (fun _ => a) (Icc 0 T) := by
    have hX : ContinuousOn (fun t : ℝ => X (t,a)) (Icc 0 T) :=
      hXc.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht => ⟨ht,mem_univ _⟩)
    apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => (univ : Set Space))
      (v := fun s x => v (s,x)) (K := L)
      (fun t ht => (hLip t (Ico_subset_Icc_self ht)).lipschitzOnWith) hX
    · intro t ht
      exact (hXV t (Ico_subset_Icc_self ht) a).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)
    · exact fun _ _ => mem_univ _
    · exact continuousOn_const
    · intro t ht
      rw [hOff t (Ico_subset_Icc_self ht) a ha]
      exact hasDerivWithinAt_const _ _ _
    · exact fun _ _ => mem_univ _
    · exact hX₀ a
  intro t ht x hx
  have hX (y : Space) (hy : R < ‖y‖) : X (t,y) = y := hStationary y hy ht
  have hY := hXY t x
  rw [hX x hx] at hY
  refine ⟨hX x hx,hY,?_⟩
  have hNear : (fun y => φ (t,y)) =ᶠ[𝓝 x] (innerSL ℝ m₀ : Space → ℝ) := by
    refine Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hx) ?_
    intro y hy
    have h := hφ t y
    rw [hX y hy] at h
    change φ (t,y) = ⟪m₀,y⟫_ℝ
    exact h
  apply ext_inner_right ℝ
  intro e
  rw [inner_gradient_left,hNear.fderiv_eq (𝕜 := ℝ),(innerSL ℝ m₀).fderiv,innerSL_apply_apply]

end ChaplyginBlowup.Acoustic
