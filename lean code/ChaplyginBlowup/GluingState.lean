import ChaplyginBlowup.Endpoint
import ChaplyginBlowup.Gluing

/-! Initial data and endpoint bounds for fields glued across a sphere of fixed radius. -/
noncomputable section

open Set Filter Metric
open scoped Topology ZeroAtInfty ContDiff

namespace ChaplyginBlowup.Gluing

private def joinSlice {E : Type*} [NormedAddCommGroup E] (r δ : ℝ) (hδ : 0 < δ)
    (f g : C₀(Space, E)) (ha : ∀ x, |‖x‖ - r| < δ → f x = g x) : C₀(Space, E) where
  toFun x := if ‖x‖ < r then f x else g x
  continuous_toFun := by
    apply Continuous.if ?_ (map_continuous f) (map_continuous g)
    intro x hx
    have hs : IsOpen {y : Space | ‖y‖ < r} := isOpen_lt continuous_norm continuous_const
    have hc : closure {y : Space | ‖y‖ < r} ⊆ {y | ‖y‖ ≤ r} :=
      closure_minimal (fun y hy => (show ‖y‖ < r from hy).le)
        (isClosed_le continuous_norm continuous_const)
    have hle : ‖x‖ ≤ r := hc hx.1
    have hge : r ≤ ‖x‖ := le_of_not_gt fun h => hx.2 (by
      rw [hs.interior_eq]
      exact h)
    apply ha
    simpa [le_antisymm hle hge] using hδ
  zero_at_infty' := by
    apply tendsto_iff_eventually.mpr
    intro p hp
    filter_upwards [(zero_at_infty f).eventually hp, (zero_at_infty g).eventually hp] with x hf hg
    by_cases hx : ‖x‖ < r
    · simpa only [if_pos hx] using hf
    · simpa only [if_neg hx] using hg

private theorem joinSlice_dist_le {E : Type*} [NormedAddCommGroup E] {r δ : ℝ} (hδ : 0 < δ)
    {f g F G : C₀(Space, E)}
    (ha : ∀ x, |‖x‖ - r| < δ → f x = g x) (hA : ∀ x, |‖x‖ - r| < δ → F x = G x) :
    dist (joinSlice r δ hδ f g ha) (joinSlice r δ hδ F G hA) ≤ max (dist f F) (dist g G) := by
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  apply (BoundedContinuousFunction.dist_le (dist_nonneg.trans (le_max_left _ _))).mpr
  intro x
  change dist (if ‖x‖ < r then f x else g x) (if ‖x‖ < r then F x else G x) ≤ _
  by_cases h : ‖x‖ < r
  · rw [if_pos h, if_pos h]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := F.toBCF) x).trans
      (le_max_left _ _)
  · rw [if_neg h, if_neg h]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := g.toBCF) (g := G.toBCF) x).trans
      (le_max_right _ _)

private def joinCurve {I E : Type*} [MetricSpace I] [NormedAddCommGroup E]
    (r δ : ℝ) (hδ : 0 < δ) (f g : C(I, C₀(Space, E)))
    (ha : ∀ t x, |‖x‖ - r| < δ → f t x = g t x) : C(I, C₀(Space, E)) where
  toFun t := joinSlice r δ hδ (f t) (g t) (ha t)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨d₁, h₁, hd₁⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt ε hε
    obtain ⟨d₂, h₂, hd₂⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt ε hε
    refine ⟨min d₁ d₂, lt_min h₁ h₂, fun a h => ?_⟩
    exact (joinSlice_dist_le hδ (ha a) (ha t)).trans_lt
      (max_lt (hd₁ (h.trans_le (min_le_left _ _))) (hd₂ (h.trans_le (min_le_right _ _))))

/-- Agreement on the annulus allows the continuous extensions of the inner and outer solutions to be glued at the final time as well. -/
theorem join_endpointState {u w : Flow} {T r δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (ha : ∀ t ∈ Ico 0 T, ∀ x : Space, |‖x‖ - r| < δ → u.v t x = w.v t x ∧ u.ρ t x = w.ρ t x)
    (hu : EndpointState u T) (hw : EndpointState w T) : EndpointState (join u w r) T := by
  obtain ⟨V, R, hu, bu⟩ := hu
  obtain ⟨W, S, hw, bw⟩ := hw
  have ha' (t : Icc (0 : ℝ) T) (x : Space) (hx : |‖x‖ - r| < δ) :
      V t x = W t x ∧ R t x = S t x := by
    let agree : Set (Icc (0 : ℝ) T) := {a | V a x = W a x ∧ R a x = S a x}
    have hc : IsClosed agree :=
      (isClosed_eq ((EndpointState.continuous_evaluation x).comp V.continuous)
        ((EndpointState.continuous_evaluation x).comp W.continuous)).inter
      (isClosed_eq ((EndpointState.continuous_evaluation x).comp R.continuous)
        ((EndpointState.continuous_evaluation x).comp S.continuous))
    apply closure_minimal ?_ hc (EndpointState.dense_before_end hT t)
    intro a h
    have h' : (a : ℝ) < T := h
    obtain ⟨hv, hr⟩ := ha a ⟨a.2.1, h'⟩ x hx
    show V a x = W a x ∧ R a x = S a x
    rw [(hu a h' x).1, (hw a h' x).1, (hu a h' x).2, (hw a h' x).2, hv, hr]
    exact ⟨rfl, rfl⟩
  let Jv := joinCurve r δ hδ V W (fun t x hx => (ha' t x hx).1)
  let Jr := joinCurve r δ hδ R S (fun t x hx => (ha' t x hx).2)
  refine ⟨Jv, Jr, fun t ht x => ?_, fun t x => ?_⟩
  · change (if ‖x‖ < r then V t x else W t x) = (join u w r).v t x ∧
      (if ‖x‖ < r then R t x else S t x) = (join u w r).ρ t x - 1
    by_cases h : ‖x‖ < r
    · simpa [join, h] using hu t ht x
    · simpa [join, h] using hw t ht x
  · change ‖if ‖x‖ < r then V t x else W t x‖ ≤ 1 ∧
      1/2 ≤ (if ‖x‖ < r then R t x else S t x) + 1 ∧
        (if ‖x‖ < r then R t x else S t x) + 1 ≤ 3/2
    by_cases h : ‖x‖ < r
    · simpa only [if_pos h] using bu t x
    · simpa only [if_neg h] using bw t x

private theorem compactSupport_join {E : Type*} [Zero E] {r : ℝ} {f g : Space → E}
    (hg : HasCompactSupport g) : HasCompactSupport (fun x => if ‖x‖ < r then f x else g x) := by
  let K := closedBall (0 : Space) r ∪ tsupport g
  have hK : IsCompact K := (isCompact_closedBall 0 r).union hg
  refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
  intro x hx
  by_cases h : ‖x‖ < r
  · exact Or.inl (by simpa [mem_closedBall, dist_zero_right] using h.le)
  · apply Or.inr
    apply subset_tsupport
    simpa [Function.mem_support, h] using hx

/-- If the initial perturbations of the exterior solution have compact support, so do both initial perturbations of the glued solution. -/
theorem join_trace_compact {u w : Flow} {r : ℝ} (hv : HasCompactSupport w.trace.v)
    (hρ : HasCompactSupport (fun x => w.trace.ρ x - 1)) :
    HasCompactSupport (join u w r).trace.v ∧ HasCompactSupport (fun x => (join u w r).trace.ρ x - 1) := by
  refine ⟨compactSupport_join hv, ?_⟩
  have he : (fun x => (join u w r).trace.ρ x - 1) =
      (fun x => if ‖x‖ < r then u.trace.ρ x - 1 else w.trace.ρ x - 1) := by
    funext x
    by_cases h : ‖x‖ < r <;> simp [join, Flow.trace, h]
  rw [he]
  exact compactSupport_join hρ

/-- Gluing preserves smoothness, nonzero vorticity, compact support of the perturbations, and the positive lower bound on the initial density in Theorem 1.1. -/
theorem join_initialConditions {u w : Flow} {T r : ℝ} (hr : 0 < r)
    (hsol : SolvesOn (join u w r) T) (hend : EndpointState (join u w r) T)
    (hv : HasCompactSupport w.trace.v)
    (hρ : HasCompactSupport (fun x => w.trace.ρ x - 1))
    (hω : curl u.trace.v 0 ≠ 0) : InitialDataConditions (join u w r).trace := by
  have hzero : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hsol.positiveTime⟩
  obtain ⟨hcv,hcρ⟩ := join_trace_compact hv hρ (u := u) (r := r)
  have hRho : ContDiff ℝ ∞ ((join u w r).ρ 0) :=
    hsol.smoothRho.comp_contDiff (f := fun x : Space => (0,x))
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨hzero,trivial⟩)
  refine ⟨hsol.smoothV_slice hzero, hRho.sub contDiff_const, hcv, hcρ, ?_, 0, ?_⟩
  · obtain ⟨_, R, htrace, hb⟩ := hend
    let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hsol.positiveTime.le⟩
    refine ⟨1/2, by norm_num, fun x => ?_⟩
    have h := (hb t₀ x).2.1
    rw [(htrace t₀ hsol.positiveTime x).2, sub_add_cancel] at h
    exact h
  · have hn : ∀ᶠ y in 𝓝 (0 : Space), ‖y‖ < r :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
    have he : (join u w r).trace.v =ᶠ[𝓝 0] u.trace.v :=
      hn.mono (fun x hx => by simp [Flow.trace, join, hx])
    simpa only [curl, he.fderiv_eq] using hω

/-- The backward ball lies in the annulus under the radius condition with factor 8. -/
theorem backward_ball_subset_annulus {T speed R t : ℝ} (hs : 0 ≤ speed)
    (hR : 8 * (1 + speed * T) < R) (ht : t ∈ Ico 0 T) {x : Space}
    (hx : |‖x‖ - R / 2| < 1) :
    closedBall x (speed * t) ⊆ {y | R / 4 < ‖y‖ ∧ ‖y‖ < R} := by
  intro y hy
  have hdist : ‖y - x‖ ≤ speed * t := by rwa [mem_closedBall, dist_eq_norm_sub] at hy
  have hyt := (abs_norm_sub_norm_le y x).trans
    (hdist.trans (mul_le_mul_of_nonneg_left ht.2.le hs))
  obtain ⟨h₁,h₂⟩ := abs_le.mp hyt
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hx
  have hv : 0 ≤ speed * T := mul_nonneg hs (ht.1.trans ht.2.le)
  exact ⟨by linarith, by linarith⟩

end ChaplyginBlowup.Gluing
