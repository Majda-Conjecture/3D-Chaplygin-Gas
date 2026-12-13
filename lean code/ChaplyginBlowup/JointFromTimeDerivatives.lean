import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! A continuous actual time derivative and a spatial derivative at
one point give the joint derivative by a uniform mean value estimate. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped Topology

namespace ChaplyginBlowup

set_option maxHeartbeats 8700000 in
theorem hasFDerivWithinAt_of_time_and_space {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} (hI : Convex ℝ I) {X : ℝ → E → F} {A : ℝ × E → F}
    (hA : ContinuousOn A (I ×ˢ (univ : Set E)))
    (hT : ∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X s x) (A (t,x)) I t)
    {t : ℝ} (ht : t ∈ I) {x : E} {D : E →L[ℝ] F} (hX : HasFDerivAt (X t) D x) :
    HasFDerivWithinAt (Function.uncurry X)
      ((fst ℝ ℝ E).smulRight (A (t,x))+D.comp (snd ℝ ℝ E)) (I ×ˢ univ) (t,x) := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let e := ε/2
  have he : 0 < e := div_pos hε (by norm_num)
  let S := I ×ˢ (univ : Set E)
  obtain ⟨δ,hδ,hClose⟩ := Metric.continuousWithinAt_iff.mp (hA (t,x) ⟨ht,mem_univ _⟩) e he
  have hNear : Metric.ball (t,x) δ ∈ 𝓝[S] (t,x) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)
  have hSpace := (Asymptotics.isLittleO_iff.mp hX.isLittleO) he
  have hProj : Tendsto Prod.snd (𝓝[S] (t,x)) (𝓝 x) := continuous_snd.continuousWithinAt
  filter_upwards [hNear,(self_mem_nhdsWithin : S ∈ 𝓝[S] (t,x)),hProj.eventually hSpace]
    with z hz hZ hSpace
  let s := z.1
  let y := z.2
  have hs : s ∈ I := hZ.1
  have hU : uIcc t s ⊆ I := (ordConnected_iff_uIcc_subset.mp hI.ordConnected) ht hs
  have hTime (r : ℝ) (hr : r ∈ uIcc t s) : dist r t ≤ dist s t := by
    rw [Real.dist_eq,Real.dist_eq]
    rcases le_total t s with h | h
    · rw [uIcc_of_le h] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1),abs_of_nonneg (sub_nonneg.mpr h)]
      exact sub_le_sub_right hr.2 _
    · rw [uIcc_of_ge h] at hr
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hr.1]
  have hAt (r : ℝ) (hr : r ∈ uIcc t s) : ‖A (r,y)-A (t,x)‖ ≤ e := by
    apply le_of_lt
    rw [← dist_eq_norm]
    apply hClose (show (r,y) ∈ S from ⟨hU hr,mem_univ _⟩)
    rw [Prod.dist_eq]
    exact (max_le_max (hTime r hr) le_rfl).trans_lt (Metric.mem_ball.mp hz)
  let g (r : ℝ) := X r y-r • A (t,x)
  have hD (r : ℝ) (hr : r ∈ uIcc t s) : HasDerivWithinAt g (A (r,y)-A (t,x)) (uIcc t s) r := by
    have h := (hT r (hU hr) y).sub (((hasDerivAt_id' r).smul_const (A (t,x))).hasDerivWithinAt)
    have hfun : ((fun q => X q y)-(fun q => q • A (t,x))) = g := by
      funext q
      rfl
    rw [hfun] at h
    simpa only [one_smul] using h.mono hU
  have hMV := (convex_uIcc (𝕜 := ℝ) t s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD hAt left_mem_uIcc right_mem_uIcc
  have hE : X s y-X t y-(s-t) • A (t,x) = g s-g t := by
    dsimp only [g]
    rw [sub_smul]
    abel
  have hEq : X s y-X t x-((s-t) • A (t,x)+D (y-x)) =
      (X s y-X t y-(s-t) • A (t,x))+(X t y-X t x-D (y-x)) := by abel
  change ‖X s y-X t x-((s-t) • A (t,x)+D (y-x))‖ ≤ ε*‖z-(t,x)‖
  rw [hEq,hE]
  calc
    _ ≤ ‖g s-g t‖+‖X t y-X t x-D (y-x)‖ := norm_add_le _ _
    _ ≤ e*‖s-t‖+e*‖y-x‖ := add_le_add hMV hSpace
    _ ≤ e*‖z-(t,x)‖+e*‖z-(t,x)‖ := add_le_add
      (mul_le_mul_of_nonneg_left (norm_fst_le (z-(t,x))) he.le)
      (mul_le_mul_of_nonneg_left (norm_snd_le (z-(t,x))) he.le)
    _ = _ := by dsimp only [e]; ring

end ChaplyginBlowup
