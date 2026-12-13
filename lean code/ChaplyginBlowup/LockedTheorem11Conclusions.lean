import ChaplyginBlowup.EndpointUniqueness

/-! Read the literal endpoint uniqueness, the uniform velocity bound and
the two terminal-neighborhood statements of Theorem 1.1 on the same
solution. Source: locked supplement, lines 616–673. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ZeroAtInfty

namespace ChaplyginBlowup

abbrev EndpointPair (T : ℝ) :=
  C(Icc (0 : ℝ) T, C₀(Space, Space)) × C(Icc (0 : ℝ) T, C₀(Space, ℝ))

def EndpointPair.restrictsTo {T : ℝ} (e : EndpointPair T) (u : Flow) : Prop :=
  ∀ t : Icc (0 : ℝ) T, (t : ℝ) < T → ∀ x, e.1 t x = u.v t x ∧ e.2 t x = u.ρ t x - 1

/-- A competing continuous extension only needs to agree before the endpoint.
The velocity bound is in the uniform norm on all of space. -/
theorem endpointState_iff_unique_extension_with_uniform_bound {T : ℝ} {u : Flow} (hT : 0 < T) :
    EndpointState u T ↔ ∃ e : EndpointPair T, e.restrictsTo u ∧
      (∀ t : Icc (0 : ℝ) T, ‖e.1 t‖ ≤ 1) ∧
      (∀ (t : Icc (0 : ℝ) T) x, 1 / 2 ≤ 1 + e.2 t x ∧ 1 + e.2 t x ≤ 3 / 2) ∧
      ∀ other : EndpointPair T, other.restrictsTo u → other = e := by
  constructor
  · rintro ⟨V, R, represents, bounds⟩
    refine ⟨(V, R), represents, ?_, ?_, ?_⟩
    · intro t
      change ‖V t‖ ≤ 1
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (BoundedContinuousFunction.norm_le zero_le_one).mpr (fun x => (bounds t x).1)
    · intro t x
      simpa only [add_comm (1 : ℝ)] using (bounds t x).2
    · intro other agrees
      have velocity : EqOn (fun t => other.1 t) (fun t => V t) {t | (t : ℝ) < T} :=
        fun t ht => ZeroAtInftyContinuousMap.ext fun x =>
          ((agrees t ht x).1).trans ((represents t ht x).1).symm
      have density : EqOn (fun t => other.2 t) (fun t => R t) {t | (t : ℝ) < T} :=
        fun t ht => ZeroAtInftyContinuousMap.ext fun x =>
          ((agrees t ht x).2).trans ((represents t ht x).2).symm
      exact Prod.ext
        (ContinuousMap.ext fun t =>
          velocity.closure other.1.continuous V.continuous (EndpointState.dense_before_end hT t))
        (ContinuousMap.ext fun t =>
          density.closure other.2.continuous R.continuous (EndpointState.dense_before_end hT t))
  · rintro ⟨e, represents, velocity, density, _⟩
    refine ⟨e.1, e.2, represents, fun t x => ⟨?_, ?_⟩⟩
    · exact (BoundedContinuousFunction.norm_coe_le_norm (e.1 t).toBCF x).trans
        (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm.le.trans (velocity t))
    · simpa only [add_comm (1 : ℝ)] using density t x

/-- Two-way statement audit. The lifespan constant is fixed before all
positive data tolerances. The initial fields, solution, time and endpoint
used in all conclusions coincide. -/
theorem theorem11_iff_locked_conclusions :
    Theorem11 ↔ ∀ s : ℝ, 5 / 2 < s → ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
        ∃ (d : Data) (u : Flow) (T : ℝ),
          InitialDataConditions d ∧ dataSize s d < ENNReal.ofReal ε ∧
          MaximalFrom u d T ∧ u.SobolevRegularity s T ∧
          (ε ≤ 1 → T ≤ C * ε ^ (-1 - η)) ∧
          (∃ e : EndpointPair T, e.restrictsTo u ∧
            (∀ t : Icc (0 : ℝ) T, ‖e.1 t‖ ≤ 1) ∧
            (∀ (t : Icc (0 : ℝ) T) x, 1 / 2 ≤ 1 + e.2 t x ∧ 1 + e.2 t x ≤ 3 / 2) ∧
            ∀ other : EndpointPair T, other.restrictsTo u → other = e) ∧
          (∀ M : ℝ, 0 < M → ∀ dTime : ℝ, 0 < dTime →
            ∃ t ∈ Ioo (max 0 (T - dTime)) T, M < ‖curl (u.v t) 0‖) ∧
          (∀ M : ℝ, 0 < M → ∀ dTime : ℝ, 0 < dTime →
            ∃ t ∈ Ioo (max 0 (T - dTime)) T,
              ENNReal.ofReal M < eLpNorm (jacobianSize (u.v t)) ⊤ volume) := by
  constructor
  · intro main s hs η hη
    obtain ⟨C, positive, construct⟩ := main s hs η hη
    refine ⟨C, positive, fun ε hε => ?_⟩
    obtain ⟨d, u, T, exampleData, lifespan⟩ := construct ε hε
    have hT := exampleData.maximal.2.1.positiveTime
    exact ⟨d, u, T, exampleData.data, exampleData.small, exampleData.maximal, exampleData.sobolev,
      lifespan, (endpointState_iff_unique_extension_with_uniform_bound hT).mp exampleData.endpoint,
      (originBlowup_iff_terminal_neighborhoods hT).mp exampleData.originBlowup,
      (gradientBlowup_iff_terminal_neighborhoods hT).mp exampleData.gradientBlowup⟩
  · intro paper s hs η hη
    obtain ⟨C, positive, construct⟩ := paper s hs η hη
    refine ⟨C, positive, fun ε hε => ?_⟩
    obtain ⟨d, u, T, data, small, maximal, regularity, lifespan, endpoint, vortical, gradient⟩ :=
      construct ε hε
    have hT := maximal.2.1.positiveTime
    exact ⟨d, u, T, ⟨data, small, maximal, regularity,
      (gradientBlowup_iff_terminal_neighborhoods hT).mpr gradient,
      (originBlowup_iff_terminal_neighborhoods hT).mpr vortical,
      (endpointState_iff_unique_extension_with_uniform_bound hT).mpr endpoint⟩, lifespan⟩

end ChaplyginBlowup
