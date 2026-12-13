import ChaplyginBlowup.AcousticFiniteProducts

/-! The finite time-L² Leibniz construction, retaining its actual
multiplier trace so that subsequent numerical estimates use the same jets. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 9000000 in
/-- A finite weak product rule constructs the time-L² product jets and
identifies every word with the corresponding Leibniz sum. -/
theorem exists_timeL2_spatialJets_of_finiteMultiplierTrace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (M : List Space → Trace T (HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E))
    (hProd : ∀ (l : List Space) (e : Space), l.length < n →
      ∀ t : Icc (0:ℝ) T, ∀ {u v : HilbertSpatialL2 E},
      IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M l t u) (M l t v + M (e::l) t u))
    (U : List Space → TimeL2 T (HilbertSpatialL2 E))
    (hU : HasTimeL2SpatialWeakDerivativesTo n U) :
    ∃ V : List Space → TimeL2 T (HilbertSpatialL2 E),
      HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ l : List Space, ∀ᵐ t ∂timeMeasure T,
        V l t = orderedJetProduct (fun j => M j (projIcc 0 T hT t))
          (fun j => U j t) l := by
  classical
  let τ := timeMeasure T
  let A (t : ℝ) (l : List Space) := M l (projIcc 0 T hT t)
  choose B hB using fun l =>
    exists_timeOperator_action (G := HilbertSpatialL2 E) (H := HilbertSpatialL2 E) (T := T)
      (fun t => A t l) (((M l).continuous.comp continuous_projIcc).continuousOn)
  let P (j : List Space × List Space) := B j.1 (U j.2)
  let V (l : List Space) := ((derivativePartitions l).map P).sum
  have hP (j : List Space × List Space) : ∀ᵐ t ∂τ, P j t = A t j.1 (U j.2 t) := hB j.1 (U j.2)
  have hSum (s : List (List Space × List Space)) : ∀ᵐ t ∂τ,
      (s.map P).sum t = (s.map fun j => A t j.1 (U j.2 t)).sum := by
    induction s with
    | nil =>
      simp only [List.map_nil,List.sum_nil]
      exact (Lp.coeFn_zero (HilbertSpatialL2 E) 2 τ).mono fun t ht => by
        simpa only [Pi.zero_apply] using ht
    | cons j s ih =>
      simp only [List.map_cons,List.sum_cons]
      filter_upwards [Lp.coeFn_add (P j) (s.map P).sum,hP j,ih] with t h₁ h₂ h₃
      rw [show (P j+(s.map P).sum) t = P j t+(s.map P).sum t from h₁,h₂,h₃]
  have hSlice (l : List Space) : ∀ᵐ t ∂τ,
      V l t = orderedJetProduct (A t) (fun j => U j t) l := hSum (derivativePartitions l)
  refine ⟨V,?_,hSlice⟩
  intro l e hl
  let I := (derivativePartitions l).toFinset
  have hU₁ : ∀ᵐ t ∂τ, ∀ p ∈ I, IsSpatialWeakDerivative e (U p.2 t) (U (e::p.2) t) := by
    apply I.eventually_all.mpr
    intro p hp
    have hLen := derivativePartitions_length (List.mem_toFinset.mp hp)
    exact hU p.2 e (by omega)
  filter_upwards [hSlice l,hSlice (e::l),hU₁] with t h₁ h₂ h₃
  rw [h₁,h₂]
  apply orderedJetProduct_weakDerivative (A t) (fun j => U j t) l e e
  intro p hp
  have hLen := derivativePartitions_length hp
  rw [add_comm]
  exact hProd p.1 e (by omega) (projIcc 0 T hT t) (h₃ p (List.mem_toFinset.mpr hp))

end ChaplyginBlowup.Acoustic
