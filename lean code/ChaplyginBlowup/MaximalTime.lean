import ChaplyginBlowup.Vorticity

/-! If the vorticity at the origin is unbounded as the final time is approached, no smooth extension past that time exists. -/
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace ChaplyginBlowup

theorem SolvesOn.continuousAt_jacobian_origin {u : Flow} {S t : ℝ}
    (hu : SolvesOn u S) (ht : t ∈ Ioo 0 S) :
    ContinuousAt (fun s => jacobianSize (u.v s) 0) t := by
  have hmem : Ico 0 S ×ˢ (univ : Set Space) ∈ 𝓝 (t, (0 : Space)) :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
      (Set.prod_mono Ioo_subset_Ico_self (Subset.rfl))
  have hV : ContDiffAt ℝ ∞ (Function.uncurry u.v) (t,0) :=
    (hu.smoothV _ ⟨⟨ht.1.le, ht.2⟩, trivial⟩).contDiffAt hmem
  have hA : ContinuousAt (fun s => fderiv ℝ (u.v s) 0) t :=
    (ContDiffAt.fderiv (g := fun _ : ℝ => (0 : Space)) (m := 0) hV contDiffAt_const (by simp)).continuousAt
  have hc (i j : Fin 3) : ContinuousAt (fun s => fderiv ℝ (u.v s) 0 (axis i) j) t :=
    (PiLp.continuous_apply _ _ j).continuousAt.comp (hA.clm_apply continuousAt_const)
  have hsum (i : Fin 3) : ContinuousAt
      (fun s => ∑ j : Fin 3, (fderiv ℝ (u.v s) 0 (axis i) j)^2) t := by
    simp only [Fin.sum_univ_three]
    exact (((hc i 0).pow 2).add ((hc i 1).pow 2)).add ((hc i 2).pow 2)
  apply Real.continuous_sqrt.continuousAt.comp
  simpa only [Fin.sum_univ_three, Pi.add_def] using ((hsum 0).add (hsum 1)).add (hsum 2)

theorem maximalFrom_of_originBlowup {u : Flow} {d : Data} {T : ℝ}
    (hdata : u.trace = d) (hu : SolvesOn u T) (hω : OriginBlowup u T) : MaximalFrom u d T := by
  refine ⟨hdata, hu, ?_⟩
  intro S hS ⟨w, hw, hagree⟩
  let J := fun s => Real.sqrt 2 * jacobianSize (w.v s) 0
  have hJ : ContinuousAt J T :=
    continuousAt_const.mul (hw.continuousAt_jacobian_origin ⟨hu.positiveTime, hS⟩)
  have hnear : ∀ᶠ s in 𝓝 T, J s < J T + 1 :=
    hJ.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let a := max 0 (T - δ / 2)
  have ha : a ∈ Ico 0 T := ⟨le_max_left .., max_lt hu.positiveTime (by linarith)⟩
  have hpos : 0 ≤ J T := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨s, hs, hlarge⟩ := hω (J T + 1) (by linarith) a ha
  have hst : s ∈ Ico 0 T := ⟨ha.1.trans hs.1.le, hs.2⟩
  rw [(hagree s hst).1] at hlarge
  have hsδ : s ∈ Metric.ball T δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
    have hlo := (le_max_right 0 (T - δ / 2)).trans_lt hs.1
    linarith
  exact (hlarge.trans_le (curl_le_jacobian (w.v s) 0)).asymm (hball hsδ)

end ChaplyginBlowup
