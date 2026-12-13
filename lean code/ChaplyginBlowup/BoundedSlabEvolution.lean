import ChaplyginBlowup.RayODE.Existence
import Mathlib.Analysis.ODE.Gronwall

/-! Actual bounded Hilbert-space evolutions for spatial regularisations. -/

noncomputable section

open Set Function ContinuousLinearMap
open scoped NNReal

namespace ChaplyginBlowup

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 1600000 in
/-- A bounded continuous operator family with a continuous forcing has a
unique differentiable evolution on the whole closed time slab. -/
theorem exists_boundedSlabEvolution {T : ℝ} (hT : 0 ≤ T) (A : ℝ → H →L[ℝ] H)
    (F : ℝ → H) (hA : ContinuousOn A (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T)) (x : H) :
    ∃ u : ℝ → H, u 0 = x ∧
      (∀ t ∈ Icc 0 T, HasDerivAt u (A t (u t) + F t) t) ∧
      ∀ v : ℝ → H, v 0 = x →
        (∀ t ∈ Icc 0 T, HasDerivAt v (A t (v t) + F t) t) → EqOn v u (Icc 0 T) := by
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
  let p : ℝ → ℝ := fun t => (projIcc 0 T hT t : ℝ)
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpm (t : ℝ) : p t ∈ Icc 0 T := (projIcc 0 T hT t).property
  have hp_id (t : ℝ) (ht : t ∈ Icc 0 T) : p t = t := by simp only [p,projIcc_of_mem hT ht]
  let f (t : ℝ) (y : H) := A (p t) y + F (p t)
  have hca : Continuous (A ∘ p) := continuousOn_univ.mp (hA.comp hp.continuousOn (fun t _ => hpm t))
  have hcf : Continuous (F ∘ p) := continuousOn_univ.mp (hF.comp hp.continuousOn (fun t _ => hpm t))
  have hf : Continuous (uncurry f) :=
    ((hca.comp continuous_fst).clm_apply continuous_snd).add (hcf.comp continuous_fst)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let N : ℝ≥0 := ⟨max M 0,le_max_right _ _⟩
  have hN (t : ℝ) (ht : t ∈ Icc 0 T) : ‖A t‖ ≤ N := (hM t ht).trans (le_max_left _ _)
  have hLip (t : ℝ) : LipschitzWith N (f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [f,dist_eq_norm,add_sub_add_right_eq_sub]
    rw [← map_sub]
    exact (A (p t)).le_of_opNorm_le (hN _ (hpm t)) _
  obtain ⟨u,h₀,hu⟩ := EulerPacketExistence.exists_solution_on_compact_interval t₀ hf hLip x
  change u 0 = x at h₀
  have hDer (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt u (A t (u t) + F t) t := by
    simpa only [f,hp_id t ht] using hu t ht
  refine ⟨u,h₀,hDer,?_⟩
  intro v hv₀ hv t ht
  let w := v - u
  have hw₀ : w 0 = 0 := by simp only [w,Pi.sub_apply,hv₀,h₀,sub_self]
  have hw (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt w (A s (w s)) s := by
    have h := (hv s hs).sub (hDer s hs)
    simpa only [w,Pi.sub_apply,map_sub,add_sub_add_right_eq_sub] using h
  have hW := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hw s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hw s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (show ‖w 0‖ ≤ 0 by rw [hw₀,norm_zero])
    (fun s hs => (A s).le_of_opNorm_le (hN s (Ico_subset_Icc_self hs)) (w s) |>.trans_eq (add_zero _).symm)
    t ht
  rw [gronwallBound_ε0,zero_mul] at hW
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hW (norm_nonneg _)))

end ChaplyginBlowup
