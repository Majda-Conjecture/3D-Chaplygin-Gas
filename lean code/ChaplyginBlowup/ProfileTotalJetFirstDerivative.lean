import ChaplyginBlowup.ProfileTotalJetProduct
import ChaplyginBlowup.ProfileTimeSpaceCommutation

/-! Read one full closed-slab differential from the time and spatial
grades of the same total-jet array, including both time faces. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Ray
open DerivativeWeight

theorem ProfileTotalJetBound.closed_first_derivative_le
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T a r : ℝ} {N p : ℕ} {u : ℝ × D → E} {H : ℕ → ℝ}
    (jets : ProfileTotalJetBound T u N p a r H) (hN : 1 ≤ N) (hT : 0 < T)
    (smooth : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (t : Icc (0:ℝ) T) (x : D) :
    ‖fderivWithin ℝ u (Icc (0:ℝ) T ×ˢ (univ : Set D)) (t,x)‖ ≤
      (H 1+H 0)*weight (1+p) a r := by
  have time : ‖derivWithin (fun s => u (s,x)) (Icc 0 T) t‖ ≤ H 1*weight (1+p) a r := by
    simpa only [norm_iteratedFDeriv_zero,profileSlabTimeSlice,iteratedDerivWithin_one,
      Nat.zero_add] using jets t 1 hN x 0
  have space : ‖fderiv ℝ (fun y => u (t,y)) x‖ ≤ H 0*weight (1+p) a r := by
    change ‖fderiv ℝ (profileSlabTimeSlice T u 0 t) x‖ ≤ _
    simpa only [norm_iteratedFDeriv_one,Nat.add_zero] using jets t 0 (Nat.zero_le _) x 1
  exact (norm_fderivWithin_closedSlab_le_time_add_space hT isOpen_univ
    (smooth.differentiableOn (by simp)) t x (mem_univ _)).trans
      ((add_le_add time space).trans_eq (add_mul _ _ _).symm)

end ChaplyginBlowup.Ray
