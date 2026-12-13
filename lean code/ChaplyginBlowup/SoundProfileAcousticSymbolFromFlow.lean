import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.RayFromParticleFlow
import ChaplyginBlowup.ProfileTotalJetProduct

/-! The lower bound for the inverse acoustic symbol uses the same forward
Jacobian and transported normal as the transverse solve. -/

noncomputable section

open Set ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

theorem closedProfile_acousticSymbol_lower_of_flow {T a r H d : ℝ}
    {N : ℕ} {K : Set Space} {X v b : SpaceTime → Space} {c : SpaceTime → ℝ}
    {m₀ : Space} (hm₀ : m₀ ≠ 0) (hH : 0 ≤ H) (hd : 0 < d)
    (hFlow : ClosedSlabFlowRegularity T X v) (C : ℕ → ℝ) (hC : C 0 ≤ H)
    (hDX : ProfileTotalJetBound T (velocityJacobian X) N 0 a r C)
    (hPhase : ∀ (t : Icc (0:ℝ) T) y, y ∈ K → b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y))
    (hc : ∀ (t : Icc (0:ℝ) T) y, y ∈ K → d ≤ |c (t,X (t,y))|) :
    let δ := d*(‖m₀‖/(1+H))^2
    0 < δ ∧ ∀ (t : Icc (0:ℝ) T) y, y ∈ K → δ ≤ |c (t,X (t,y))| * ‖b (t,X (t,y))‖^2 := by
  intro δ
  have hden : 0 < 1+H := by positivity
  have hn : 0 < ‖m₀‖/(1+H) := div_pos (norm_pos_iff.mpr hm₀) hden
  refine ⟨mul_pos hd (pow_pos hn _),?_⟩
  intro t y hy
  let F := velocityJacobian X (t,y)
  let m := b (t,X (t,y))
  have hPullback : F.adjoint m = m₀ := by
    change (velocityJacobian X (t,y)).adjoint (b (t,X (t,y))) = m₀
    rw [hPhase t y hy,transportedPhaseCovector_pullback (hFlow.jacobian_isUnit t y)]
  have hSize : ‖F‖ ≤ H := by
    have h : ‖F‖ ≤ C 0 := by
      simpa [F,profileSlabTimeSlice,norm_iteratedFDeriv_zero,weight] using hDX t 0 (Nat.zero_le N) y 0
    exact h.trans hC
  have hNorm : ‖m₀‖/(1+H) ≤ ‖m‖ := by
    apply (div_le_iff₀ hden).2
    rw [← hPullback]
    calc
      ‖F.adjoint m‖ ≤ ‖F‖*‖m‖ := by simpa only [adjoint.norm_map] using F.adjoint.le_opNorm m
      _ ≤ ‖m‖*(1+H) := by
        rw [mul_comm ‖m‖]
        exact mul_le_mul_of_nonneg_right (hSize.trans (by linarith)) (norm_nonneg _)
  exact mul_le_mul (hc t y hy) (pow_le_pow_left₀ hn.le hNorm _) (sq_nonneg _) (hd.le.trans (hc t y hy))

end ChaplyginBlowup.Acoustic
