import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Uniformly convergent derivatives pass to the limit on the closed
convex cylinders used for the reference solution and its initial trace. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped Topology ContDiff

namespace ChaplyginBlowup

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 9200000 in
theorem hasFDerivWithinAt_of_uniform_derivative_limit {s : Set X} (hs : Convex ℝ s)
    {u : ℕ → X → E} {D : ℕ → X → X →L[ℝ] E} {v : X → E} {Dv : X → X →L[ℝ] E}
    (hD : TendstoUniformlyOn D Dv atTop s)
    (hu : ∀ n y, y ∈ s → HasFDerivWithinAt (u n) (D n y) s y)
    (hv : ∀ y ∈ s, Tendsto (fun n => u n y) atTop (𝓝 (v y))) {x : X} (hx : x ∈ s) :
    HasFDerivWithinAt v (Dv x) s x := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.mp hD) δ hδ)
  have hb (n : ℕ) (hn : N ≤ n) (y : X) (hy : y ∈ s) : ‖D n y-Dv y‖ ≤ δ := by
    have h := (hN n hn y hy).le
    rw [dist_comm,dist_eq_norm] at h
    exact h
  have hClose (n : ℕ) (hn : N ≤ n) (y : X) (hy : y ∈ s) :
      ‖D n y-D N y‖ ≤ 2*δ := by
    rw [show D n y-D N y = (D n y-Dv y)+(Dv y-D N y) by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev (Dv y),two_mul]
    exact add_le_add (hb n hn y hy) (hb N le_rfl y hy)
  have hLip (y : X) (hy : y ∈ s) :
      ‖(v y-u N y)-(v x-u N x)‖ ≤ (2*δ)*‖y-x‖ := by
    have h : Tendsto (fun n => (u n y-u N y)-(u n x-u N x)) atTop
        (𝓝 ((v y-u N y)-(v x-u N x))) :=
      ((hv y hy).sub tendsto_const_nhds).sub ((hv x hx).sub tendsto_const_nhds)
    apply le_of_tendsto h.norm
    filter_upwards [eventually_ge_atTop N] with n hn
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => u n z-u N z) (f' := fun z => D n z-D N z)
      (fun z hz => (hu n z hz).sub (hu N z hz)) (fun z hz => hClose n hn z hz) hs hx hy
  have hSmall := (Asymptotics.isLittleO_iff.mp (hu N x hx).isLittleO) hδ
  filter_upwards [hSmall, (self_mem_nhdsWithin : s ∈ 𝓝[s] x)] with y hNy hy
  have hErr : ‖(D N x-Dv x) (y-x)‖ ≤ δ*‖y-x‖ :=
    (D N x-Dv x).le_of_opNorm_le (hb N le_rfl x hx) (y-x)
  have hEq : v y-v x-Dv x (y-x) =
      ((v y-u N y)-(v x-u N x))+
      (u N y-u N x-D N x (y-x))+(D N x-Dv x) (y-x) := by
    rw [sub_apply]
    abel
  rw [hEq]
  calc
    _ ≤ ‖(v y-u N y)-(v x-u N x)‖ +
        ‖u N y-u N x-D N x (y-x)‖ + ‖(D N x-Dv x) (y-x)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2*δ)*‖y-x‖+δ*‖y-x‖+δ*‖y-x‖ := add_le_add (add_le_add (hLip y hy) hNy) hErr
    _ = _ := by dsimp [δ]; ring

set_option maxHeartbeats 9500000 in
theorem hasFTaylorSeriesUpToOn_of_uniform_jet_limits {s : Set X} (hs : Convex ℝ s)
    (hUnique : UniqueDiffOn ℝ s) {u : ℕ → X → E} (hu : ∀ n, ContDiffOn ℝ ∞ (u n) s)
    {p : X → FormalMultilinearSeries ℝ X E}
    (hLim : ∀ k : ℕ, TendstoUniformlyOn
      (fun n x => iteratedFDerivWithin ℝ k (u n) s x) (fun x => p x k) atTop s) :
    HasFTaylorSeriesUpToOn ∞ (fun x => (p x 0).curry0) p s := by
  have hTaylor (n : ℕ) :
      HasFTaylorSeriesUpToOn ∞ (u n) (ftaylorSeriesWithin ℝ (u n) s) s :=
    (hu n).ftaylorSeriesWithin hUnique
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro k hk x hx
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => X) E
    have hCurried : TendstoUniformlyOn
        (fun n z => L (iteratedFDerivWithin ℝ (k+1) (u n) s z))
        (fun z => L (p z (k+1))) atTop s :=
      L.isometry.uniformContinuous.comp_tendstoUniformlyOn (hLim (k+1))
    exact hasFDerivWithinAt_of_uniform_derivative_limit hs hCurried
      (fun n z hz => (hTaylor n).fderivWithin k hk z hz)
      (fun z hz => (hLim k).tendsto_at hz) hx
  · intro k hk
    exact (hLim k).continuousOn (Eventually.of_forall fun n => (hTaylor n).cont k hk).frequently

end ChaplyginBlowup
