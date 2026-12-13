import ChaplyginBlowup.RayODE.Existence
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual globally Lipschitz particle paths form invertible
time slices and preserve central symmetry. -/

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace ChaplyginBlowup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 9100000 in
theorem exists_particleFlow {v : ℝ → E → E} {K : ℝ≥0}
    (hv : Continuous (Function.uncurry v)) (hK : ∀ t, LipschitzWith K (v t)) :
    ∃ X : ℝ → ℝ → E → E,
      (∀ s x, X s s x = x) ∧
      (∀ t s x, HasDerivAt (fun r => X r s x) (v t (X t s x)) t) ∧
      (∀ t r s x, X t r (X r s x) = X t s x) ∧
      (∀ t s x y, dist (X t s x) (X t s y) ≤ Real.exp ((K:ℝ)*|t-s|)*dist x y) ∧
      ((∀ t x, v t (-x) = -v t x) → ∀ t s x, X t s (-x) = -X t s x) := by
  have hSol (s : ℝ) (x : E) := EulerPacketExistence.exists_global_solution
    (f := fun t => v (t+s))
    (hv.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
    (fun t => hK (t+s)) x
  choose u hInit hDer using hSol
  let X (t s : ℝ) (x : E) := u s x (t-s)
  have hX₀ (s : ℝ) (x : E) : X s s x = x := by simpa only [X,sub_self] using hInit s x
  have hX (t s : ℝ) (x : E) : HasDerivAt (fun r => X r s x) (v t (X t s x)) t := by
    have h := (hDer s x (t-s)).scomp t ((hasDerivAt_id' t).sub_const s)
    simpa only [X,Function.comp_def,sub_add_cancel,one_smul] using h
  have hUniq {f g : ℝ → E} {s : ℝ}
      (hf : ∀ t, HasDerivAt f (v t (f t)) t) (hg : ∀ t, HasDerivAt g (v t (g t)) t)
      (he : f s = g s) : f = g :=
    ODE_solution_unique_univ (s := fun _ => (univ : Set E))
      (fun t => (hK t).lipschitzOnWith) (fun t => ⟨hf t,mem_univ _⟩)
      (fun t => ⟨hg t,mem_univ _⟩) he
  have hCompose (t r s : ℝ) (x : E) : X t r (X r s x) = X t s x := by
    have h := hUniq (s := r) (fun t => hX t r (X r s x)) (fun t => hX t s x) (hX₀ _ _)
    exact congrFun h t
  have hL (t s : ℝ) (x y : E) : dist (X t s x) (X t s y) ≤ Real.exp ((K:ℝ)*|t-s|)*dist x y := by
    by_cases ht : s ≤ t
    · have h := dist_le_of_trajectories_ODE hK
        (fun r _ => (hX r s x).continuousAt.continuousWithinAt)
        (fun r _ => (hX r s x).hasDerivWithinAt)
        (fun r _ => (hX r s y).continuousAt.continuousWithinAt)
        (fun r _ => (hX r s y).hasDerivWithinAt)
        (show dist (X s s x) (X s s y) ≤ dist x y by simp only [hX₀,le_refl])
        t ⟨ht,le_rfl⟩
      simpa only [abs_of_nonneg (sub_nonneg.mpr ht),mul_comm (dist x y)] using h
    let w (r : ℝ) (z : E) := -v (-r) z
    let f (r : ℝ) := X (-r) s x
    let g (r : ℝ) := X (-r) s y
    have hRev (r : ℝ) : LipschitzWith K (w r) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      change dist (-v (-r) a) (-v (-r) b) ≤ _
      rw [dist_neg_neg]
      exact (hK (-r)).dist_le_mul a b
    have hD (r : ℝ) (a : E) : HasDerivAt (fun q => X (-q) s a) (w r (X (-r) s a)) r := by
      have h := (hX (-r) s a).scomp r (hasDerivAt_neg r)
      simpa only [Function.comp_def,w,neg_one_smul] using h
    have h₀ : dist (f (-s)) (g (-s)) ≤ dist x y := by simp only [f,g,neg_neg,hX₀,le_refl]
    have h := dist_le_of_trajectories_ODE hRev
      (fun r _ => (hD r x).continuousAt.continuousWithinAt)
      (fun r _ => (hD r x).hasDerivWithinAt)
      (fun r _ => (hD r y).continuousAt.continuousWithinAt)
      (fun r _ => (hD r y).hasDerivWithinAt)
      h₀ (-t) ⟨neg_le_neg (le_of_not_ge ht),le_rfl⟩
    have he : -t-(-s) = |t-s| := by rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ht))]; ring
    simpa only [f,g,neg_neg,he,mul_comm (dist x y)] using h
  refine ⟨X,hX₀,hX,hCompose,hL,?_⟩
  intro hOdd t s x
  have hN (r : ℝ) : HasDerivAt (fun r => -X r s x) (v r (-X r s x)) r := by
    rw [hOdd]
    exact (hX r s x).neg
  have hE : X s s (-x) = -X s s x := by simp only [hX₀]
  exact congrFun (hUniq (fun r => hX r s (-x)) hN hE) t

set_option maxHeartbeats 9000000 in
theorem continuous_particleFlow_of_bounded_speed {v : ℝ → E → E} {K M : ℝ}
    (hV : ∀ t x, ‖v t x‖ ≤ M) (X : ℝ → ℝ → E → E)
    (hInit : ∀ s x, X s s x = x)
    (hX : ∀ t s x, HasDerivAt (fun r => X r s x) (v t (X t s x)) t)
    (hComp : ∀ t r s x, X t r (X r s x) = X t s x)
    (hL : ∀ t s x y, dist (X t s x) (X t s y) ≤ Real.exp (K*|t-s|)*dist x y) :
    Continuous (fun z : ℝ × ℝ × E => X z.1 z.2.1 z.2.2) := by
  have hSpeed (t r s : ℝ) (x : E) : dist (X t s x) (X r s x) ≤ M*dist t r := by
    rw [dist_eq_norm,dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hX y s x).hasDerivWithinAt) (fun y _ => hV y (X y s x)) (mem_univ r) (mem_univ t)
  apply continuous_iff_continuousAt.mpr
  intro z
  let L := Real.exp (K*|z.1-z.2.1|)
  let F (w : ℝ × ℝ × E) := X w.1 w.2.1 w.2.2
  let B (w : ℝ × ℝ × E) :=
    M*dist w.1 z.1+L*(M*dist z.2.1 w.2.1+dist w.2.2 z.2.2)
  have hC : Continuous B :=
    (continuous_fst.dist continuous_const |>.const_mul M).add
      (((continuous_const.dist continuous_snd.fst).const_mul M).add
        (continuous_snd.snd.dist continuous_const) |>.const_mul L)
  have hZ : B z = 0 := by simp [B]
  have hCost (w : ℝ × ℝ × E) : dist (F w) (F z) ≤ B w := by
    let a := X z.2.1 w.2.1 w.2.2
    have hMove : X z.1 z.2.1 a = X z.1 w.2.1 w.2.2 := hComp _ _ _ _
    have hA : dist a z.2.2 ≤ M*dist z.2.1 w.2.1+dist w.2.2 z.2.2 := by
      have hm := hSpeed z.2.1 w.2.1 w.2.1 w.2.2
      rw [hInit] at hm
      exact (dist_triangle a w.2.2 z.2.2).trans (add_le_add hm le_rfl)
    calc
      _ ≤ dist (F w) (X z.1 w.2.1 w.2.2)+dist (X z.1 w.2.1 w.2.2) (F z) :=
        dist_triangle _ _ _
      _ ≤ _ := add_le_add (hSpeed w.1 z.1 w.2.1 w.2.2) (by
        rw [← hMove]
        exact (hL z.1 z.2.1 a z.2.2).trans (mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le))
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hCost (hZ ▸ hC.tendsto z)

def particleFlowHomeomorph (X : ℝ → ℝ → E → E)
    (hInit : ∀ s x, X s s x = x)
    (hComp : ∀ t r s x, X t r (X r s x) = X t s x)
    (hCont : ∀ t s, Continuous (X t s)) (t s : ℝ) : E ≃ₜ E where
  toFun := X t s
  invFun := X s t
  left_inv x := (hComp s t s x).trans (hInit s x)
  right_inv x := (hComp t s t x).trans (hInit t x)
  continuous_toFun := hCont t s
  continuous_invFun := hCont s t

theorem particleFlow_origin_of_odd {X : ℝ → ℝ → E → E}
    (hOdd : ∀ t s x, X t s (-x) = -X t s x) (t s : ℝ) : X t s 0 = 0 := by
  have h : X t s 0 = -(X t s 0) := by simpa only [neg_zero] using hOdd t s 0
  have hh : (2:ℝ) • X t s 0 = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp hh).resolve_left two_ne_zero

end ChaplyginBlowup
