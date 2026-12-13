import ChaplyginBlowup.PhysicalParticleFlow
import Mathlib.Analysis.Calculus.Deriv.Linear

/-! A small lifted flow induces the physical phase-graph flow. The
frequency-dependent size of the graph multiplies only the displacement
from the identity. This is the first-variation bound used for the seed. -/

noncomputable section
open Set ContinuousLinearMap
open scoped NNReal

namespace ChaplyginBlowup.Seed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If the angular rate is the phase covector applied to the spatial rate,
the initialized graph is invariant. Forward and inverse spatial maps obey
the same displacement-distortion estimate. -/
theorem exists_phaseGraph_particleFlow {B : ℝ → (E × ℝ) → E} (L : E →L[ℝ] ℝ)
    (hB : Continuous (Function.uncurry B)) {K : ℝ≥0}
    (hK : ∀ t, LipschitzWith K (fun y => (B t y,L (B t y)))) :
    ∃ Φ : ℝ → ℝ → E ≃ₜ E,
      (∀ s x, Φ s s x = x) ∧
      (∀ t r s x, Φ t r (Φ r s x) = Φ t s x) ∧
      (∀ t s x, HasDerivAt (fun r => Φ r s x) (B t (Φ t s x,L (Φ t s x))) t) ∧
      ∀ t s x y, ‖(Φ t s x-Φ t s y)-(x-y)‖ ≤
        (max 1 ‖L‖*((K:ℝ)*|t-s|)*Real.exp ((K:ℝ)*|t-s|))*‖x-y‖ := by
  let J : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod L
  let M : E × ℝ →L[ℝ] ℝ := snd ℝ E ℝ - L.comp (fst ℝ E ℝ)
  let H (t : ℝ) (y : E × ℝ) := J (B t y)
  have cH : Continuous (Function.uncurry H) := J.continuous.comp hB
  obtain ⟨G,start,rate,comp,lip,_⟩ := exists_particleFlow (v := H) cH hK
  let X (t s : ℝ) (x : E) := (G t s (J x)).1
  have gr (t s : ℝ) (x : E) : G t s (J x) = J (X t s x) := by
    have deriv (r : ℝ) : HasDerivAt (fun q => M (G q s (J x))) 0 r := by
      have d := M.hasFDerivAt.comp_hasDerivAt r (rate r s (J x))
      change HasDerivAt (fun q => M (G q s (J x))) (M (H r (G r s (J x)))) r at d
      have zero : M (H r (G r s (J x))) = 0 := sub_self _
      rwa [zero] at d
    have same := is_const_of_deriv_eq_zero (fun r => (deriv r).differentiableAt) (fun r => (deriv r).deriv) t s
    rw [start] at same
    refine Prod.ext ?_ ?_
    · rfl
    · change (G t s (J x)).2 = L (X t s x)
      exact sub_eq_zero.mp (same.trans (sub_self (L x)))
  have init (s : ℝ) (x : E) : X s s x = x := by
    change (G s s (J x)).1 = x
    rw [start]
    rfl
  have group (t r s : ℝ) (x : E) : X t r (X r s x) = X t s x := by
    change (G t r (J (X r s x))).1 = (G t s (J x)).1
    rw [← gr r s x,comp]
  have cx (t s : ℝ) : Continuous (X t s) := by
    have lipG : LipschitzWith ⟨Real.exp ((K:ℝ)*|t-s|),(Real.exp_pos _).le⟩ (G t s) :=
      LipschitzWith.of_dist_le_mul (lip t s)
    exact continuous_fst.comp (lipG.continuous.comp J.continuous)
  let Φ := particleFlowHomeomorph X init group cx
  refine ⟨Φ,init,group,?_,?_⟩
  · intro t s x
    have h := (fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t (rate t s (J x))
    rw [gr t s x] at h
    exact h
  intro t s x y
  let F (r : ℝ) := G r s (J x)-G r s (J y)
  let D (r : ℝ) := H r (G r s (J x))-H r (G r s (J y))
  let interval := Icc (min t s) (max t s)
  have ds (r : ℝ) (hr : r ∈ interval) : |r-s| ≤ |t-s| := by
    rcases le_total t s with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      apply abs_le.mpr
      have lo : t ≤ r := by simpa only [min_eq_left h] using hr.1
      have hi : r ≤ s := by simpa only [max_eq_right h] using hr.2
      constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      apply abs_le.mpr
      have lo : s ≤ r := by simpa only [min_eq_right h] using hr.1
      have hi : r ≤ t := by simpa only [max_eq_left h] using hr.2
      constructor <;> linarith
  have dBound (r : ℝ) (hr : r ∈ interval) :
      ‖D r‖ ≤ ((K:ℝ)*Real.exp ((K:ℝ)*|t-s|))*‖J x-J y‖ := by
    have h := (hK r).dist_le_mul (G r s (J x)) (G r s (J y))
    dsimp only [D]
    rw [← dist_eq_norm]
    refine h.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    exact (lip r s (J x) (J y)).trans (by
      rw [dist_eq_norm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ds r hr) K.coe_nonneg))
  have move := (convex_Icc (min t s) (max t s)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => ((rate r s (J x)).sub (rate r s (J y))).hasDerivWithinAt) dBound
    (show s ∈ interval from ⟨min_le_right _ _,le_max_right _ _⟩)
    (show t ∈ interval from ⟨min_le_left _ _,le_max_left _ _⟩)
  have fstart : F s = J x-J y := by simp only [F,start]
  have graph : ‖J x-J y‖ ≤ max 1 ‖L‖*‖x-y‖ := by
    rw [← map_sub]
    change max ‖x-y‖ ‖L (x-y)‖ ≤ _
    exact max_le (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_left 1 ‖L‖) (norm_nonneg (x-y)))
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right 1 ‖L‖) (norm_nonneg (x-y))))
  calc
    ‖(Φ t s x-Φ t s y)-(x-y)‖ ≤ ‖F t-F s‖ := by
      rw [fstart]
      exact (norm_fst_le (F t - (J x-J y)))
    _ ≤ (((K:ℝ)*Real.exp ((K:ℝ)*|t-s|))*‖J x-J y‖)*‖t-s‖ := move
    _ ≤ (((K:ℝ)*Real.exp ((K:ℝ)*|t-s|))*(max 1 ‖L‖*‖x-y‖))*‖t-s‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left graph (by positivity)) (norm_nonneg _)
    _ = _ := by rw [Real.norm_eq_abs]; ring

/-- On the actual closed time cylinder, only the lifted rates on that
interval enter the particle equation and the distortion estimate. -/
theorem exists_closed_phaseGraph_particleFlow {T : ℝ} (hT : 0 ≤ T) (L : E →L[ℝ] ℝ)
    (B : ℝ → (E × ℝ) → E)
    (hB : ContinuousOn (Function.uncurry B) (Icc 0 T ×ˢ univ)) {K : ℝ≥0}
    (hK : ∀ t ∈ Icc 0 T, LipschitzWith K (fun y => (B t y,L (B t y)))) :
    ∃ Φ : ℝ → ℝ → E ≃ₜ E,
      (∀ s x, Φ s s x = x) ∧
      (∀ t r s x, Φ t r (Φ r s x) = Φ t s x) ∧
      (∀ t ∈ Icc 0 T, ∀ s x, HasDerivWithinAt (fun r => Φ r s x)
        (B t (Φ t s x,L (Φ t s x))) (Icc 0 T) t) ∧
      (∀ t s x y, ‖(Φ t s x-Φ t s y)-(x-y)‖ ≤
        (max 1 ‖L‖*((K:ℝ)*|t-s|)*Real.exp ((K:ℝ)*|t-s|))*‖x-y‖) ∧
      ∀ t s, LipschitzWith
        (Real.toNNReal (1+max 1 ‖L‖*((K:ℝ)*|t-s|)*Real.exp ((K:ℝ)*|t-s|))) (Φ t s) := by
  let R (t : ℝ) := projIcc 0 T hT t
  let W (t : ℝ) (y : E × ℝ) := B (R t) y
  have cR : Continuous R := continuous_projIcc (h := hT)
  have read (t : ℝ) (ht : t ∈ Icc 0 T) : (R t : ℝ) = t := by
    exact congrArg Subtype.val (projIcc_of_mem (h := hT) ht)
  have cW : Continuous (Function.uncurry W) := hB.comp_continuous
    ((continuous_subtype_val.comp (cR.comp continuous_fst)).prodMk continuous_snd)
    (fun z => ⟨(R z.1).property,mem_univ _⟩)
  obtain ⟨Φ,start,group,ode,bound⟩ := exists_phaseGraph_particleFlow L (B := W) cW
    (fun t => hK (R t) (R t).property)
  refine ⟨Φ,start,group,?_,bound,?_⟩
  · intro t ht s x
    simpa only [W,read t ht] using (ode t s x).hasDerivWithinAt (s := Icc 0 T)
  · intro t s
    let C := max 1 ‖L‖*((K:ℝ)*|t-s|)*Real.exp ((K:ℝ)*|t-s|)
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ (by linarith : 0 ≤ 1+C), dist_eq_norm, dist_eq_norm]
    calc
      ‖Φ t s x-Φ t s y‖ = ‖(Φ t s x-Φ t s y-(x-y))+(x-y)‖ := by rw [sub_add_cancel]
      _ ≤ C*‖x-y‖+‖x-y‖ := (norm_add_le _ _).trans
        (add_le_add (bound t s x y) le_rfl)
      _ = (1+C)*‖x-y‖ := by ring

end ChaplyginBlowup.Seed
