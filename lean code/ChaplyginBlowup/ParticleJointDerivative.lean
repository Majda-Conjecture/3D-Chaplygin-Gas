import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Particle maps can grow linearly in the spatial label. A local
mean-value estimate joins their time and spatial derivatives without
requiring a bounded spatial representative. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped Topology Interval

namespace ChaplyginBlowup

private theorem norm_sub_le_of_mem_timeSegment {t s a : ℝ} (ha : a ∈ uIcc t s) :
    ‖a-t‖ ≤ ‖s-t‖ := by
  by_cases h : t ≤ s
  · rw [uIcc_of_le h] at ha
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ha.1),
      Real.norm_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_sub_right ha.2 _
  · have h' : s ≤ t := le_of_lt (lt_of_not_ge h)
    rw [uIcc_of_ge h'] at ha
    rw [Real.norm_of_nonpos (sub_nonpos.mpr ha.2),
      Real.norm_of_nonpos (sub_nonpos.mpr h')]
    exact neg_le_neg (sub_le_sub_right ha.1 _)

/-- Join the two partial derivatives on a closed time interval.
Only continuity of the actual time derivative in both variables is needed. -/
theorem hasFDerivWithinAt_of_particlePartials
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l r t : ℝ} {x : X} (ht : t ∈ Icc l r)
    {U A : ℝ → X → E} {B : X →L[ℝ] E}
    (hT : ∀ s ∈ Icc l r, ∀ y, HasDerivWithinAt (fun a => U a y) (A s y) (Icc l r) s)
    (hA : ContinuousOn (Function.uncurry A) (Icc l r ×ˢ (univ : Set X)))
    (hX : HasFDerivAt (U t) B x) :
    HasFDerivWithinAt (Function.uncurry U)
      ((fst ℝ ℝ X).smulRight (A t x)+B.comp (snd ℝ ℝ X))
      (Icc l r ×ˢ (univ : Set X)) (t,x) := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let S := Icc l r ×ˢ (univ : Set X)
  let c := ε/2
  have hc : 0 < c := div_pos hε (by norm_num)
  have hp : (t,x) ∈ S := ⟨ht,mem_univ x⟩
  obtain ⟨δ,hδ,hCont⟩ := Metric.continuousWithinAt_iff.mp (hA (t,x) hp) c hc
  have hNear : ∀ᶠ z : ℝ × X in 𝓝[S] (t,x), dist z (t,x) < δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)
  have hSpace : ∀ᶠ y in 𝓝 x, ‖U t y-U t x-B (y-x)‖ ≤ c*‖y-x‖ :=
    (Asymptotics.isLittleO_iff.mp hX.isLittleO) hc
  have hSnd : Tendsto Prod.snd (𝓝[S] (t,x)) (𝓝 x) :=
    continuous_snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,hNear,hSnd.eventually hSpace] with z hz hzδ hzs
  have hCover : uIcc t z.1 ⊆ Icc l r := uIcc_subset_Icc ht hz.1
  let g (s : ℝ) := U s z.2-(s-t) • A t x
  have hDer (s : ℝ) (hs : s ∈ uIcc t z.1) :
      HasDerivWithinAt g (A s z.2-A t x) (uIcc t z.1) s := by
    have h := (hT s (hCover hs) z.2).mono hCover
    have hlin := ((hasDerivWithinAt_id s (uIcc t z.1)).sub_const t).smul_const (A t x)
    change HasDerivWithinAt ((fun a => U a z.2)-fun a => (id a-t) • A t x)
      (A s z.2-A t x) (uIcc t z.1) s
    simpa only [one_smul] using h.sub hlin
  have hDerBound (s : ℝ) (hs : s ∈ uIcc t z.1) : ‖A s z.2-A t x‖ ≤ c := by
    have hdist : dist (s,z.2) (t,x) ≤ dist z (t,x) := by
      rw [dist_eq_norm,dist_eq_norm]
      change max ‖s-t‖ ‖z.2-x‖ ≤ max ‖z.1-t‖ ‖z.2-x‖
      exact max_le_max (norm_sub_le_of_mem_timeSegment hs) le_rfl
    have h := hCont (show (s,z.2) ∈ S from ⟨hCover hs,mem_univ _⟩) (hdist.trans_lt hzδ)
    exact (by simpa only [Function.uncurry,dist_eq_norm] using h.le)
  have hTime : ‖U z.1 z.2-U t z.2-(z.1-t) • A t x‖ ≤ c*‖z.1-t‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDer hDerBound
      (convex_uIcc t z.1) left_mem_uIcc right_mem_uIcc
    rw [show g t = U t z.2 from by simp [g] ] at h
    refine (le_of_eq ?_).trans h
    congr 1
    dsimp only [g]
    abel
  have he : U z.1 z.2-U t x-((z.1-t) • A t x+B (z.2-x)) =
      (U z.1 z.2-U t z.2-(z.1-t) • A t x)+(U t z.2-U t x-B (z.2-x)) := by
    abel
  change ‖U z.1 z.2-U t x-((z.1-t) • A t x+B (z.2-x))‖ ≤ _
  rw [he]
  calc
    _ ≤ c*‖z.1-t‖+c*‖z.2-x‖ :=
      (norm_add_le _ _).trans (add_le_add hTime hzs)
    _ ≤ c*‖z-(t,x)‖+c*‖z-(t,x)‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (z-(t,x))) hc.le)
        (mul_le_mul_of_nonneg_left (norm_snd_le (z-(t,x))) hc.le)
    _ = ε*‖z-(t,x)‖ := by dsimp only [c]; ring

end ChaplyginBlowup
