import ChaplyginBlowup.EulerFinitePropagation
import ChaplyginBlowup.GluingState

/-! The exact annular agreement used in the compact-data step of Theorem 1.1. -/

noncomputable section

open Set Metric

namespace ChaplyginBlowup.Gluing

private theorem solves_restrict {u : Flow} {T S : ℝ} (hT : 0 < T) (hTS : T ≤ S)
    (hu : SolvesOn u S) : SolvesOn u T := by
  have hi : Ico 0 T ⊆ Ico 0 S := fun _ ht => ⟨ht.1,ht.2.trans_le hTS⟩
  exact ⟨hT,hu.smoothV.mono (prod_mono hi Subset.rfl),
    hu.smoothRho.mono (prod_mono hi Subset.rfl),
    fun t ht => hu.positiveRho t (hi ht),fun t ht => hu.mass t (hi ht),
    fun t ht => hu.momentum t (hi ht)⟩

/-- Agreement on the original broad annulus gives the fixed annular overlap
needed for gluing throughout the reference solution's lifetime. -/
theorem annulus_agreement_of_initial {T S R speed : ℝ} {u w : Flow}
    (hu : SolvesOn u T) (hw : SolvesOn w S) (hTS : T ≤ S) (hspeed : 0 ≤ speed)
    (hR : 8*(1+speed*T) < R)
    (hSpeed : ∀ t ∈ Ico 0 T, ∀ x, ‖u.v t x‖ + (u.ρ t x)⁻¹ ≤ speed)
    (hInit : ∀ x : Space, R/4 < ‖x‖ → ‖x‖ < R → u.v 0 x = w.v 0 x ∧ u.ρ 0 x = w.ρ 0 x) :
    ∀ t ∈ Ico 0 T, ∀ x : Space, |‖x‖-R/2| < 1 →
      u.v t x = w.v t x ∧ u.ρ t x = w.ρ t x := by
  let d := R-8*(1+speed*T)
  have hd : 0 < d := sub_pos.mpr hR
  let speed' := speed+d/(16*T)
  have hd' : 0 < d/(16*T) := div_pos hd (mul_pos (by norm_num) hu.positiveTime)
  have hs' : speed < speed' := lt_add_of_pos_right _ hd'
  have hR' : 8*(1+speed'*T) < R := by
    have hEq : speed'*T = speed*T+d/16 := by
      dsimp only [speed']
      field_simp [hu.positiveTime.ne']
    rw [hEq]
    dsimp only [d] at hd ⊢
    linarith only [hd]
  intro t ht x hx
  have hBall := backward_ball_subset_annulus (hspeed.trans hs'.le) hR' ht hx
  rcases eq_or_lt_of_le ht.1 with h₀ | ht₀
  · have hx' : x ∈ closedBall x (speed'*t) := by simp [← h₀]
    exact h₀ ▸ hInit x (hBall hx').1 (hBall hx').2
  · exact solutions_eq_at_of_initial_ball ht₀ ht.2 hspeed
      (mul_lt_mul_of_pos_right hs' ht₀) x hu (solves_restrict hu.positiveTime hTS hw)
      (fun s hs => hSpeed s ⟨hs.1.le,hs.2.trans ht.2⟩)
      (fun y hy => hInit y (hBall (ball_subset_closedBall hy)).1 (hBall (ball_subset_closedBall hy)).2)

end ChaplyginBlowup.Gluing
