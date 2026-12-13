import ChaplyginBlowup.ParticleFlowOutsideSupport

/-! Odd physical velocity gives an odd particle flow and advected
phase, and an even phase normal. All statements use the closed slab. -/

noncomputable section

open Set InnerProductSpace ContinuousLinearMap
open scoped ContDiff NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open Acoustic

theorem fderiv_even_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : Differentiable ℝ f) (hOdd : Function.Odd f) (x : Space) :
    fderiv ℝ f (-x) = fderiv ℝ f x := by
  let N : Space →L[ℝ] Space := -ContinuousLinearMap.id ℝ Space
  have hN : HasFDerivAt (fun y : Space => -y) N x := (hasFDerivAt_id x).neg
  have hD := ((hf (-x)).hasFDerivAt.comp x hN).fderiv
  have he : (fun y : Space => f (-y)) = -f := funext hOdd
  change fderiv ℝ (fun y => f (-y)) x = _ at hD
  rw [he,fderiv_neg] at hD
  apply ContinuousLinearMap.ext
  intro y
  have hy := congrArg (fun A : Space →L[ℝ] E => A y) hD
  simpa only [N,comp_apply,neg_apply,id_apply,map_neg,neg_inj] using hy.symm

theorem particleFlow_odd_of_odd {T : ℝ} {L : ℝ≥0}
    {v X : SpaceTime → Space}
    (hLip : ∀ t ∈ Icc 0 T, LipschitzWith L (fun x => v (t,x)))
    (hXc : ContinuousOn X (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hX₀ : ∀ a, X (0,a) = a)
    (hXV : ∀ t ∈ Icc 0 T, ∀ a, HasDerivWithinAt (fun s => X (s,a))
      (v (t,X (t,a))) (Icc 0 T) t)
    (hOdd : ∀ t ∈ Icc 0 T, Function.Odd (fun x => v (t,x))) :
    ∀ t ∈ Icc 0 T, ∀ a, X (t,-a) = -X (t,a) := by
  intro t ht a
  have hX (b : Space) : ContinuousOn (fun s : ℝ => X (s,b)) (Icc 0 T) :=
    hXc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs,mem_univ _⟩)
  have hEq : EqOn (fun s => X (s,-a)) (fun s => -X (s,a)) (Icc 0 T) := by
    apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => (univ : Set Space))
      (v := fun s x => v (s,x)) (K := L)
      (fun s hs => (hLip s (Ico_subset_Icc_self hs)).lipschitzOnWith) (hX (-a))
    · intro s hs
      exact (hXV s (Ico_subset_Icc_self hs) (-a)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)
    · exact fun _ _ => mem_univ _
    · exact (hX a).neg
    · intro s hs
      have hs' := Ico_subset_Icc_self hs
      have hVal : v (s,-X (s,a)) = -v (s,X (s,a)) := hOdd s hs' (X (s,a))
      rw [hVal]
      exact ((hXV s hs' a).neg).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    · exact fun _ _ => mem_univ _
    · rw [hX₀,hX₀]
  exact hEq ht

theorem transportedPhase_reflection {T : ℝ} {X Y : SpaceTime → Space}
    {φ : SpaceTime → ℝ} (m₀ : Space)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hXodd : ∀ t ∈ Icc 0 T, ∀ a, X (t,-a) = -X (t,a))
    (hXY : ∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x)
    (hRead : ∀ t ∈ Icc 0 T, ∀ a, φ (t,X (t,a)) = ⟪m₀,a⟫_ℝ) :
    ∀ t ∈ Icc 0 T, ∀ x, Y (t,-x) = -Y (t,x) ∧ φ (t,-x) = -φ (t,x) ∧
      gradient (fun y => φ (t,y)) (-x) = gradient (fun y => φ (t,y)) x := by
  intro t ht x
  have hY (y : Space) : Y (t,-y) = -Y (t,y) := by
    have he := hXodd t ht (Y (t,y))
    rw [(hXY t y).2] at he
    exact (congrArg (fun q => Y (t,q)) he).symm.trans ((hXY t (-Y (t,y))).1)
  have hReadY (y : Space) : φ (t,y) = ⟪m₀,Y (t,y)⟫_ℝ := by
    have h := hRead t ht (Y (t,y))
    rw [(hXY t y).2] at h
    exact h
  have hOdd : Function.Odd (fun y => φ (t,y)) := fun y => by
    change φ (t,-y) = -φ (t,y)
    rw [hReadY (-y),hY y,inner_neg_right,hReadY y]
  have hSlice : Differentiable ℝ (fun y => φ (t,y)) :=
    (contDiffOn_univ.mp (hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y _ => ⟨ht,mem_univ y⟩))).differentiable (by simp)
  refine ⟨hY x,hOdd x,?_⟩
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left,inner_gradient_left,fderiv_even_of_odd hSlice hOdd]

end ChaplyginBlowup.Ray
