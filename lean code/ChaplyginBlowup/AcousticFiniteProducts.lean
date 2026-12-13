import ChaplyginBlowup.AcousticFiniteMultiplierTrace
import ChaplyginBlowup.TimeL2ContinuousSpatialMultiplier

/-! Finite weak spatial products on continuous traces and time L² fields. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 5000000 in
/-- Assemble the actual ordered products of a continuous multiplier family. -/
theorem exists_trace_spatialJets_of_multiplierTrace
    {T : ℝ} {n : ℕ} (K : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (M : List Space → Trace T (HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E))
    (hRep : ∀ l : List Space, l.length ≤ n → ∀ t u,
      (M l t u : Space → E) =ᵐ[volume] fun x => orderedDerivative l (K t) x (u x))
    (hProd : ∀ l e, l.length < n → ∀ t {u v : HilbertSpatialL2 E},
      IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M l t u) (M l t v+M (e::l) t u))
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    ∃ V : List Space → Trace T (HilbertSpatialL2 E),
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      (∀ t, (V [] t : Space → E) =ᵐ[volume] fun x => K t x (U [] t x)) ∧
      ∀ t l, V l t = orderedJetProduct (fun j => M j t) (fun j => U j t) l := by
  have hCont (s : List (List Space × List Space)) :
      Continuous (fun t : Icc (0:ℝ) T => (s.map (fun p => M p.1 t (U p.2 t))).sum) := by
    induction s with
    | nil => exact continuous_const
    | cons p s ih =>
      change Continuous ((fun t : Icc (0:ℝ) T => M p.1 t (U p.2 t))+
        (fun t : Icc (0:ℝ) T => (s.map (fun q => M q.1 t (U q.2 t))).sum))
      exact ((M p.1).continuous.clm_apply (U p.2).continuous).add ih
  let V (l : List Space) : Trace T (HilbertSpatialL2 E) :=
    ⟨fun t => spatialWeakOrderedProduct (fun j => M j t) (fun j => U j t) l,
      hCont (derivativePartitions l)⟩
  refine ⟨V,?_,?_,fun _ _ => rfl⟩
  · intro t l e hl
    change IsSpatialWeakDerivative e
      (orderedJetProduct (fun j => M j t) (fun j => U j t) l)
      (orderedJetProduct (fun j => M j t) (fun j => U j t) (e::l))
    apply orderedJetProduct_weakDerivative (fun j => M j t) (fun j => U j t) l e e
    intro p hp
    have hLen := derivativePartitions_length hp
    rw [add_comm]
    exact hProd p.1 e (by omega) t (hU t p.2 e (by omega))
  · intro t
    change (spatialWeakOrderedProduct (fun j => M j t) (fun j => U j t) [] : Space → E) =ᵐ[volume] _
    rw [spatialWeakOrderedProduct_nil]
    exact hRep [] (Nat.zero_le n) t (U [] t)

set_option maxHeartbeats 5000000 in
/-- A finite coefficient family preserves the finite Sobolev order of
the given continuous trace, with its actual product as zeroth field. -/
theorem exists_trace_spatialJets_of_finiteMultiplier
    {T : ℝ} {n : ℕ} (K : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (hK : ∀ t, ContDiff ℝ ∞ (K t))
    (hJets : HasContinuousBoundedSpatialDerivativesTo n K)
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    ∃ V : List Space → Trace T (HilbertSpatialL2 E),
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      ∀ t, (V [] t : Space → E) =ᵐ[volume] fun x => K t x (U [] t x) := by
  obtain ⟨M,hRep,hProd⟩ := exists_finite_spatialMultiplierTrace K hK hJets
  obtain ⟨V,hV,hBase,_⟩ := exists_trace_spatialJets_of_multiplierTrace K M hRep hProd U hU
  exact ⟨V,hV,hBase⟩

set_option maxHeartbeats 9000000 in
/-- Construct the finite product jets together with the actual multipliers
and exact ordered product on each almost-everywhere time slice. -/
theorem exists_timeL2_spatialJets_of_finiteMultiplier_with_slices
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (K : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (hK : ∀ t, ContDiff ℝ ∞ (K t))
    (hJets : HasContinuousBoundedSpatialDerivativesTo n K)
    (U : List Space → TimeL2 T (HilbertSpatialL2 E))
    (hU : HasTimeL2SpatialWeakDerivativesTo n U) :
    ∃ (M : List Space → Trace T (HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E))
      (V : List Space → TimeL2 T (HilbertSpatialL2 E)),
      (∀ l : List Space, l.length ≤ n → ∀ t u,
        (M l t u : Space → E) =ᵐ[volume] fun x => orderedDerivative l (K t) x (u x)) ∧
      HasTimeL2SpatialWeakDerivativesTo n V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = K (projIcc 0 T hT t) x (U [] t x)) ∧
      ∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂timeMeasure T,
        V l t = orderedJetProduct (fun j => M j (projIcc 0 T hT t)) (fun j => U j t) l := by
  classical
  obtain ⟨M,hRep,hProd⟩ := exists_finite_spatialMultiplierTrace K hK hJets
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
  refine ⟨M,V,hRep,?_,?_,fun l _ => hSlice l⟩
  · intro l e hl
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
  · filter_upwards [hSlice []] with t ht
    rw [orderedJetProduct_nil] at ht
    rw [ht]
    exact hRep [] (Nat.zero_le n) (projIcc 0 T hT t) (U [] t)

set_option maxHeartbeats 3300000 in
/-- Only bounded coefficient derivatives through `n` are needed to form
the actual time L² product and its weak spatial derivatives through `n`. -/
theorem exists_timeL2_spatialJets_of_finiteMultiplier
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (K : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (hK : ∀ t, ContDiff ℝ ∞ (K t))
    (hJets : HasContinuousBoundedSpatialDerivativesTo n K)
    (U : List Space → TimeL2 T (HilbertSpatialL2 E))
    (hU : HasTimeL2SpatialWeakDerivativesTo n U) :
    ∃ V : List Space → TimeL2 T (HilbertSpatialL2 E),
      HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = K (projIcc 0 T hT t) x (U [] t x) := by
  obtain ⟨_,V,_,hV,hBase,_⟩ :=
    exists_timeL2_spatialJets_of_finiteMultiplier_with_slices hT n K hK hJets U hU
  exact ⟨V,hV,hBase⟩

end ChaplyginBlowup.Acoustic
