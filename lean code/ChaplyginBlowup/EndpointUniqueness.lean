import ChaplyginBlowup.Endpoint

/-! Read the uniqueness and terminal-neighborhood quantifiers in
Theorem 1.1 of the locked supplement. -/

noncomputable section

open Set MeasureTheory
open scoped ZeroAtInfty ENNReal

namespace ChaplyginBlowup

private theorem endpoint_extension_eq {T : ℝ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E]
    {U V : C(Icc (0:ℝ) T, C₀(Space,E))}
    (same : ∀ (t : Icc (0:ℝ) T), (t:ℝ) < T → ∀ x, U t x = V t x) : U = V := by
  apply ContinuousMap.ext
  intro t
  have closed : IsClosed {s : Icc (0:ℝ) T | U s = V s} := isClosed_eq U.continuous V.continuous
  exact closure_minimal (fun s hs => ZeroAtInftyContinuousMap.ext (same s hs)) closed
    (EndpointState.dense_before_end hT t)

theorem EndpointState.unique_pair {u : Flow} {T : ℝ} (hT : 0 < T) (h : EndpointState u T) :
    ∃! e : C(Icc (0:ℝ) T, C₀(Space,Space)) × C(Icc (0:ℝ) T, C₀(Space,ℝ)),
      (∀ (t : Icc (0:ℝ) T), (t:ℝ) < T → ∀ x,
        e.1 t x = u.v t x ∧ e.2 t x = u.ρ t x-1) ∧
      ∀ (t : Icc (0:ℝ) T) x, ‖e.1 t x‖ ≤ 1 ∧ 1/2 ≤ e.2 t x+1 ∧ e.2 t x+1 ≤ 3/2 := by
  obtain ⟨V,R,rep,cap⟩ := h
  refine ⟨⟨V,R⟩,⟨rep,cap⟩,fun e he => ?_⟩
  exact Prod.ext
    (endpoint_extension_eq hT (fun t ht x => ((he.1 t ht x).1).trans ((rep t ht x).1).symm))
    (endpoint_extension_eq hT (fun t ht x => ((he.1 t ht x).2).trans ((rep t ht x).2).symm))

private theorem terminal_neighborhoods_iff {T : ℝ} (hT : 0 < T) {p : ℝ → Prop} :
    (∀ a ∈ Ico 0 T, ∃ t ∈ Ioo a T, p t) ↔
      ∀ d : ℝ, 0 < d → ∃ t ∈ Ioo (max 0 (T-d)) T, p t := by
  constructor
  · intro h d hd
    exact h (max 0 (T-d)) ⟨le_max_left _ _,max_lt hT (sub_lt_self T hd)⟩
  · intro h a ha
    have dpos : 0 < T-a := sub_pos.mpr ha.2
    have eq : max 0 (T-(T-a)) = a := by rw [sub_sub_cancel,max_eq_right ha.1]
    rw [← eq]
    exact h (T-a) dpos

theorem originBlowup_iff_terminal_neighborhoods {u : Flow} {T : ℝ} (hT : 0 < T) :
    OriginBlowup u T ↔ ∀ M : ℝ, 0 < M → ∀ d : ℝ, 0 < d →
      ∃ t ∈ Ioo (max 0 (T-d)) T, M < ‖curl (u.v t) 0‖ := by
  exact forall_congr' fun _ => imp_congr_right fun _ => terminal_neighborhoods_iff hT

theorem gradientBlowup_iff_terminal_neighborhoods {u : Flow} {T : ℝ} (hT : 0 < T) :
    GradientBlowup u T ↔ ∀ M : ℝ, 0 < M → ∀ d : ℝ, 0 < d →
      ∃ t ∈ Ioo (max 0 (T-d)) T, ENNReal.ofReal M < eLpNorm (jacobianSize (u.v t)) ⊤ volume := by
  exact forall_congr' fun _ => imp_congr_right fun _ => terminal_neighborhoods_iff hT

end ChaplyginBlowup
