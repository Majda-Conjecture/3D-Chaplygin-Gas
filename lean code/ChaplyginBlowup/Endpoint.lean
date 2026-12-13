import ChaplyginBlowup.Statement

/-! Bounds on the velocity and density up to and including the final time in Theorem 1.1. -/
noncomputable section

open Set
open scoped ZeroAtInfty

namespace ChaplyginBlowup.EndpointState

/-- Evaluation at a fixed spatial point is continuous on C₀ with the uniform norm. -/
theorem continuous_evaluation {E : Type*} [NormedAddCommGroup E] (x : Space) :
    Continuous (fun f : C₀(Space, E) => f x) := by
  apply (LipschitzWith.mk_one ?_).continuous
  intro f g
  exact BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x

/-- For T > 0, the half-open interval [0, T) is dense in [0, T]. -/
theorem dense_before_end {T : ℝ} (hT : 0 < T) :
    Dense {t : Icc (0 : ℝ) T | (t : ℝ) < T} := by
  let earlier : Set (Icc (0 : ℝ) T) := {a | (a : ℝ) < T}
  have hImage : (Subtype.val : Icc (0 : ℝ) T → ℝ) '' earlier = Ico 0 T := by
    ext a
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2.1, ha⟩
    · intro ha
      exact ⟨⟨a, ha.1, ha.2.le⟩, ha.2, rfl⟩
  intro t
  change t ∈ closure earlier
  rw [closure_subtype, hImage, closure_Ico hT.ne]
  exact t.2

private theorem extension_eq_of_agrees_before_end {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 < T) {V W : C(Icc (0 : ℝ) T, C₀(Space, E))}
    (h : ∀ t : Icc (0 : ℝ) T, (t : ℝ) < T → ∀ x, V t x = W t x) : V = W := by
  apply ContinuousMap.ext
  exact congrFun (Continuous.ext_on (dense_before_end hT) V.continuous W.continuous
    (fun t ht => ZeroAtInftyContinuousMap.ext (h t ht)))

/-- The solution uniquely determines both continuous extensions to the closed time interval in Theorem 1.1. -/
theorem iff_existsUnique_extension_pair {u : Flow} {T : ℝ} (hT : 0 < T) :
    EndpointState u T ↔
      ∃! p : C(Icc (0 : ℝ) T, C₀(Space, Space)) × C(Icc (0 : ℝ) T, C₀(Space, ℝ)),
        (∀ t : Icc (0 : ℝ) T, (t : ℝ) < T → ∀ x,
          p.1 t x = u.v t x ∧ p.2 t x = u.ρ t x - 1) ∧
        ∀ t : Icc (0 : ℝ) T, ∀ x, ‖p.1 t x‖ ≤ 1 ∧ 1/2 ≤ p.2 t x + 1 ∧ p.2 t x + 1 ≤ 3/2 := by
  constructor
  · rintro ⟨V, R, hleft, hbounds⟩
    refine ⟨(V, R), ⟨hleft, hbounds⟩, ?_⟩
    rintro ⟨V', R'⟩ ⟨hleft', _⟩
    exact Prod.ext
      (extension_eq_of_agrees_before_end hT (fun t ht x =>
        (hleft' t ht x).1.trans (hleft t ht x).1.symm))
      (extension_eq_of_agrees_before_end hT (fun t ht x =>
        (hleft' t ht x).2.trans (hleft t ht x).2.symm))
  · rintro ⟨⟨V, R⟩, ⟨hleft, hbounds⟩, _⟩
    exact ⟨V, R, hleft, hbounds⟩

/-- Continuity in the uniform norm extends the pointwise bounds on the velocity and density to the final time. -/
theorem of_left_bounds {u : Flow} {T : ℝ} (hT : 0 < T)
    (V : C(Icc (0 : ℝ) T, C₀(Space, Space))) (R : C(Icc (0 : ℝ) T, C₀(Space, ℝ)))
    (hleft : ∀ t : Icc (0 : ℝ) T, (t : ℝ) < T → ∀ x,
      V t x = u.v t x ∧ R t x = u.ρ t x - 1)
    (hb : ∀ t ∈ Ico 0 T, ∀ x, ‖u.v t x‖ ≤ 1 ∧ 1/2 ≤ u.ρ t x ∧ u.ρ t x ≤ 3/2) :
    EndpointState u T := by
  refine ⟨V, R, hleft, fun t x => ?_⟩
  let earlier : Set (Icc (0 : ℝ) T) := {a | (a : ℝ) < T}
  have ht : t ∈ closure earlier := dense_before_end hT t
  have hv := (continuous_evaluation x).comp V.continuous
  have hr : Continuous (fun a => R a x + 1) :=
    ((continuous_evaluation x).comp R.continuous).add continuous_const
  let bounded : Set (Icc (0 : ℝ) T) := {a | ‖V a x‖ ≤ 1 ∧ 1/2 ≤ R a x + 1 ∧ R a x + 1 ≤ 3/2}
  have hc : IsClosed bounded :=
    (isClosed_le hv.norm continuous_const).inter
      ((isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const))
  apply closure_minimal ?_ hc ht
  intro a ha
  obtain ⟨hv, hr⟩ := hleft a ha x
  show ‖V a x‖ ≤ 1 ∧ 1/2 ≤ R a x + 1 ∧ R a x + 1 ≤ 3/2
  rw [hv, hr, sub_add_cancel]
  exact hb a ⟨a.2.1, ha⟩ x

end ChaplyginBlowup.EndpointState
