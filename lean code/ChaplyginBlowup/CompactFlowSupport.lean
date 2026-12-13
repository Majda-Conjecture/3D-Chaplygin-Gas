import ChaplyginBlowup.EulerFinitePropagation
import ChaplyginBlowup.Gluing

/-! The equilibrium outside compact Cauchy data provides a common compact
spatial support for the smooth perturbations of the glued solution. -/

noncomputable section

open Set Metric
open scoped ContDiff

namespace ChaplyginBlowup.Gluing

private def equilibrium : Flow := ⟨fun _ _ => 0,fun _ _ => 1⟩

private theorem equilibrium_solves {T : ℝ} (hT : 0 < T) : SolvesOn equilibrium T := by
  refine ⟨hT,contDiffOn_const,contDiffOn_const,fun _ _ _ => one_pos,?_,?_⟩
  · intro t ht x
    simp [equilibrium,divergence]
  · intro t ht x
    simp [equilibrium,gradient]

/-- Outside the initial radius enlarged by the equilibrium characteristic
speed, a smooth solution agrees pointwise with the actual constant solution. -/
theorem flow_constant_outside_expanding_ball {u : Flow} {T R₀ : ℝ}
    (hu : SolvesOn u T)
    (hInit : ∀ x : Space, R₀ < ‖x‖ → u.v 0 x = 0 ∧ u.ρ 0 x = 1) :
    ∀ t ∈ Ico 0 T, ∀ x : Space, R₀+t < ‖x‖ → u.v t x = 0 ∧ u.ρ t x = 1 := by
  intro t ht x hx
  rcases eq_or_lt_of_le ht.1 with h₀ | h₀
  · subst t
    exact hInit x (by simpa only [add_zero] using hx)
  · let R := ‖x‖-R₀
    have hR : (1:ℝ)*t < R := by dsimp only [R]; linarith only [hx]
    have hEq := solutions_eq_at_of_initial_ball h₀ ht.2 (by norm_num) hR x
      (equilibrium_solves hu.positiveTime) hu (fun _ _ _ => by simp [equilibrium])
      (fun y hy => by
        have hdist : ‖y-x‖ < R := by rwa [mem_ball,dist_eq_norm] at hy
        have hcomp : |‖y‖-‖x‖| ≤ ‖y-x‖ := abs_norm_sub_norm_le _ _
        have hY : R₀ < ‖y‖ := by
          have h := (abs_le.mp hcomp).1
          dsimp only [R] at hdist
          linarith only [hdist,h]
        obtain ⟨hv,hρ⟩ := hInit y hY
        exact ⟨hv.symm,hρ.symm⟩)
    exact ⟨hEq.1.symm,hEq.2.symm⟩

theorem join_support_on_common_ball {u w : Flow} {T R₀ r : ℝ} (hw : SolvesOn w T)
    (hInit : ∀ x : Space, R₀ < ‖x‖ → w.v 0 x = 0 ∧ w.ρ 0 x = 1) :
    ∀ t ∈ Ico 0 T, ∀ x : Space, max r (R₀+T) < ‖x‖ →
      (join u w r).v t x = 0 ∧ (join u w r).ρ t x = 1 := by
  intro t ht x hx
  have hr : ¬ ‖x‖ < r := not_lt_of_ge ((le_max_left r _).trans hx.le)
  have hRT : R₀+t < R₀+T := by linarith only [ht.2]
  have hX : R₀+t < ‖x‖ := hRT.trans ((le_max_right r _).trans_lt hx)
  simpa only [join,if_neg hr] using flow_constant_outside_expanding_ball hw hInit t ht x hX

/-- For the bounded-speed solution used in the main theorem, its classical
trace determines it throughout any common time interval. -/
theorem solutions_agree_from_trace {u w : Flow} {S S' V : ℝ}
    (hu : SolvesOn u S) (hw : SolvesOn w S') (hV : 0 ≤ V)
    (hSpeed : ∀ t ∈ Ico 0 S, ∀ x, ‖u.v t x‖ + (u.ρ t x)⁻¹ ≤ V)
    (hInit : u.trace = w.trace) :
    AgreesBefore u w (min S S') := by
  let S₀ := min S S'
  have hT : 0 < S₀ := lt_min hu.positiveTime hw.positiveTime
  have hRestrict {Y : Flow} {A : ℝ} (h : SolvesOn Y A) (ha : S₀ ≤ A) : SolvesOn Y S₀ := by
    have hSub : Ico 0 S₀ ⊆ Ico 0 A := fun _ ht => ⟨ht.1,ht.2.trans_le ha⟩
    exact ⟨hT,h.smoothV.mono (prod_mono hSub (subset_univ _)),
      h.smoothRho.mono (prod_mono hSub (subset_univ _)),
      fun t ht => h.positiveRho t (hSub ht),fun t ht => h.mass t (hSub ht),
      fun t ht => h.momentum t (hSub ht)⟩
  have hV₀ : u.v 0 = w.v 0 := congrArg Data.v hInit
  have hρ₀ : u.ρ 0 = w.ρ 0 := congrArg Data.ρ hInit
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h₀ | h₀
  · subst t
    exact ⟨hV₀,hρ₀⟩
  have hEq (x : Space) := solutions_eq_at_of_initial_ball h₀ ht.2 hV
    (lt_add_one (V*t)) x (hRestrict hu (min_le_left _ _)) (hRestrict hw (min_le_right _ _))
    (fun r hr => hSpeed r ⟨hr.1.le,hr.2.trans (ht.2.trans_le (min_le_left S S'))⟩)
    (fun a _ => ⟨congrFun hV₀ a,congrFun hρ₀ a⟩)
  exact ⟨funext fun x => (hEq x).1,funext fun x => (hEq x).2⟩

/-- The bounded solution of the theorem determines its trace class,
and no other smooth solution from those data can have a longer lifespan. -/
theorem lifespan_from_same_data {u w : Flow} {d : Data} {T S : ℝ}
    (h : MaximalFrom u d T) (hEnd : EndpointState u T)
    (hw : SolvesOn w S) (hTrace : w.trace = d) :
    AgreesBefore u w (min T S) ∧ S ≤ T := by
  obtain ⟨V,R,hRep,hBound⟩ := hEnd
  have hSpeed (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) : ‖u.v t x‖ + (u.ρ t x)⁻¹ ≤ 3 := by
    let t' : Icc (0 : ℝ) T := ⟨t,ht.1,ht.2.le⟩
    obtain ⟨hV,hR⟩ := hRep t' ht.2 x
    obtain ⟨hV₀,hR₀,_⟩ := hBound t' x
    rw [hV] at hV₀
    have hρ : 1/2 ≤ u.ρ t x := by rw [hR] at hR₀; linarith only [hR₀]
    have hInv : (u.ρ t x)⁻¹ ≤ 2 := by
      have hI := one_div_le_one_div_of_le (by norm_num : 0 < (1:ℝ)/2) hρ
      simpa only [one_div,inv_inv] using hI
    linarith only [hV₀,hInv]
  have hEq := solutions_agree_from_trace h.2.1 hw (by norm_num) hSpeed (h.1.trans hTrace.symm)
  refine ⟨hEq,le_of_not_gt fun hS => ?_⟩
  exact h.2.2 S hS ⟨w,hw,(min_eq_left hS.le) ▸ hEq⟩

end ChaplyginBlowup.Gluing
