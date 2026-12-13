import ChaplyginBlowup.SeedFiniteCenterGradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The phase at the centre is identically zero. The time derivative of
the spatial-angular Jacobian there is the spatial-angular Jacobian of
the Eulerian time jet, also at the endpoints of the seed interval. -/
noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed
open Acoustic

set_option backward.isDefEq.respectTransparency false in
theorem center_profile_jet_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) (f : SpaceTime × ℝ → E) :
    let I := Icc (0:ℝ) T
    let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let d (t : ℝ) := fderiv ℝ (fun y : Space × ℝ => f ((t,y.1),y.2)) (0,0)
    let dt (z : SpaceTime × ℝ) := fderivWithin ℝ f Ω z ((1,0),0)
    ContDiffOn ℝ ∞ f Ω →
    ∀ t ∈ I, HasDerivWithinAt d
      (fderiv ℝ (fun y : Space × ℝ => dt ((t,y.1),y.2)) (0,0)) I t := by
  intro I Ω d dt sm t ht
  let e : SpaceTime × ℝ := ((1,0),0)
  let A : Space × ℝ →L[ℝ] SpaceTime × ℝ :=
    ((0 : Space × ℝ →L[ℝ] ℝ).prod (fst ℝ Space ℝ)).prod (snd ℝ Space ℝ)
  let applyTime := ContinuousLinearMap.apply ℝ E e
  let restrict := (compL ℝ (Space × ℝ) (SpaceTime × ℝ) E).flip A
  let p : SpaceTime × ℝ := ((t,0),0)
  have hp : p ∈ Ω := ⟨⟨ht,mem_univ _⟩,mem_univ _⟩
  have unique : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have dense : p ∈ closure (interior Ω) := by
    simpa only [Ω,I,interior_prod_eq,interior_univ,interior_Icc,closure_prod_eq,closure_univ,
      closure_Ioo hT.ne] using hp
  have sym := (sm p hp).isSymmSndFDerivWithinAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)) unique dense hp
  have second := ((sm.fderivWithin unique (m := ∞) (by simp)).differentiableOn
    (by simp) p hp).hasFDerivWithinAt
  have fixed (s : ℝ) : HasFDerivAt (fun y : Space × ℝ => ((s,y.1),y.2)) A (0,0) :=
    (((hasFDerivAt_const s (0:Space × ℝ)).prodMk (fst ℝ Space ℝ).hasFDerivAt).prodMk
      (snd ℝ Space ℝ).hasFDerivAt)
  have fixed_mem (s : ℝ) (hs : s ∈ I) : ∀ᶠ y : Space × ℝ in nhds (0,0),
      ((s,y.1),y.2) ∈ Ω := Filter.Eventually.of_forall fun _ => ⟨⟨hs,mem_univ _⟩,mem_univ _⟩
  have dj (s : ℝ) (hs : s ∈ I) : d s = restrict (fderivWithin ℝ f Ω ((s,0),0)) := by
    have hd := (sm.differentiableOn (by simp) ((s,0),0) ⟨⟨hs,mem_univ _⟩,mem_univ _⟩).hasFDerivWithinAt
    exact (hd.comp_hasFDerivAt (0,0) (fixed s) (fixed_mem s hs)).fderiv
  have line : HasDerivWithinAt (fun s : ℝ => ((s,(0:Space)),(0:ℝ))) e I t :=
    ((hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I (0:Space))).prodMk
      (hasDerivWithinAt_const t I (0:ℝ))
  have mapped : MapsTo (fun s : ℝ => ((s,(0:Space)),(0:ℝ))) I Ω :=
    fun _ hs => ⟨⟨hs,mem_univ _⟩,mem_univ _⟩
  have time := restrict.hasFDerivAt.comp_hasDerivWithinAt t
    (second.comp_hasDerivWithinAt t line mapped)
  have spatial := ((applyTime.hasFDerivAt.comp_hasFDerivWithinAt p second).comp_hasFDerivAt
    (0,0) (fixed t) (fixed_mem t ht)).fderiv
  apply (time.congr_of_mem dj ht).congr_deriv
  change _ = fderiv ℝ ((applyTime ∘ fderivWithin ℝ f Ω) ∘ (fun y : Space × ℝ => ((t,y.1),y.2))) (0,0)
  rw [spatial]
  exact ContinuousLinearMap.ext fun y => sym e (A y)

end ChaplyginBlowup.Seed
