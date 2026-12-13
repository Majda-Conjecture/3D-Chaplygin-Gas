import ChaplyginBlowup.FiniteTimeL2MultiplierTraceProduct
import ChaplyginBlowup.SpatialCoefficientTraceContinuity

/-! The ordinary Leibniz terms of a physical multiplier on continuous
slab traces retain the same spatial weak derivative relations. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The actual ordered Leibniz sum as a continuous trace. -/
def spatialMultiplierTraceProduct {T : ℝ}
    (M : List Space → Trace T (HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K))
    (U : List Space → Trace T (HilbertSpatialL2 K)) (w : List Space) :
    Trace T (HilbertSpatialL2 K) := by
  let f (p : List Space × List Space) (t : Icc (0:ℝ) T) := M p.1 t (U p.2 t)
  have hf (p : List Space × List Space) : Continuous (f p) :=
    (M p.1).continuous.clm_apply (U p.2).continuous
  have hSum (s : List (List Space × List Space)) :
      Continuous (fun t => (s.map (fun p => f p t)).sum) := by
    induction s with
    | nil => simpa only [List.map_nil,List.sum_nil] using
        (continuous_const (y := (0 : HilbertSpatialL2 K)))
    | cons p s ih =>
      simpa only [List.map_cons,List.sum_cons,Pi.add_def] using (hf p).add ih
  exact ⟨fun t => (derivativePartitions w |>.map (fun p => f p t)).sum,hSum (derivativePartitions w)⟩

omit [CompleteSpace K] in
set_option maxHeartbeats 5700000 in
/-- Apply all Leibniz terms to the original two trace families, including
both time endpoints. Their weak derivatives are computed term by term. -/
theorem exists_spatialMultiplierTraceProduct {T : ℝ} {n : ℕ}
    (M : List Space → Trace T (HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K))
    (U : List Space → Trace T (HilbertSpatialL2 K))
    (hM : ∀ (w : List Space) (e : Space), w.length < n → ∀ t : Icc (0:ℝ) T,
      ∀ {u v : HilbertSpatialL2 K}, IsSpatialWeakDerivative e u v →
        IsSpatialWeakDerivative e (M w t u) (M w t v+M (e::w) t u))
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun w => U w t)) :
    ∃ V : List Space → Trace T (HilbertSpatialL2 K),
      (∀ w t, V w t = orderedJetProduct (fun j => M j t) (fun j => U j t) w) ∧
      ∀ t, HasSpatialWeakDerivativesTo n (fun w => V w t) := by
  let V := spatialMultiplierTraceProduct M U
  refine ⟨V,fun w t => rfl,?_⟩
  intro t w e hw
  change IsSpatialWeakDerivative e
    (orderedJetProduct (fun j => M j t) (fun j => U j t) w)
    (orderedJetProduct (fun j => M j t) (fun j => U j t) (e::w))
  apply orderedJetProduct_weakDerivative (fun j => M j t) (fun j => U j t) w e e
  intro p hp
  have hLen := derivativePartitions_length hp
  rw [add_comm]
  exact hM p.1 e (by omega) t (hU t p.2 e (by omega))

set_option maxHeartbeats 9000000 in
/-- The continuous bounded spatial coefficient derivatives of the actual
background give the Leibniz traces of its action on the same solution. -/
theorem exists_spatialMultiplierTraceProduct_of_boundedWords {T : ℝ} (hT : 0 ≤ T)
    (A : Icc (0:ℝ) T → Space → K →L[ℝ] K)
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (hAword : ∀ n, HasContinuousBoundedSpatialDerivativesTo n A)
    (U : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun w => U w t)) :
    ∃ V : List Space → Trace T (HilbertSpatialL2 K),
      (∀ t : Icc (0:ℝ) T, (V [] t : Space → K) =ᵐ[volume] fun x => A t x (U [] t x)) ∧
      (∀ n t, HasSpatialWeakDerivativesTo n (fun w => V w t)) := by
  obtain ⟨b,hb,_⟩ := exists_uniformSpatialDerivativeCaps_of_continuousBoundedSpatialDerivatives hT hAword
  let M (w : List Space) : Trace T (HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K) :=
    ⟨fun t => spatialOrderedMultiplier (hA t) b (hb t) w,
      (hAword w.length).continuous_spatialOrderedMultiplier hA b hb w le_rfl⟩
  have hStep (n : ℕ) (w : List Space) (e : Space) (_ : w.length < n)
      (t : Icc (0:ℝ) T) {u v : HilbertSpatialL2 K} (h : IsSpatialWeakDerivative e u v) :
      IsSpatialWeakDerivative e (M w t u) (M w t v+M (e::w) t u) :=
    h.spatialOrderedMultiplier (hA t) b (hb t) w
  let V := spatialMultiplierTraceProduct M U
  have hW (n : ℕ) : ∀ t, HasSpatialWeakDerivativesTo n (fun w => V w t) := by
    obtain ⟨Q,hQ,hQd⟩ := exists_spatialMultiplierTraceProduct M U (hStep n) (hU n)
    have he (w : List Space) : V w = Q w := ContinuousMap.ext (fun t => (hQ w t).symm)
    simpa only [he] using hQd
  refine ⟨V,?_,hW⟩
  intro t
  have hMem : MemLp (A t) ⊤ (volume : Measure Space) :=
    memLp_top_of_bound (hA t).continuous.aestronglyMeasurable (b [])
      (Eventually.of_forall (hb t []))
  have hVnil : V [] t = M [] t (U [] t) := by
    simp [V,spatialMultiplierTraceProduct,derivativePartitions]
  rw [hVnil]
  rw [show M [] t = spatialCoefficientL2 hMem from spatialOrderedMultiplier_nil (hA t) b (hb t) hMem]
  exact spatialCoefficientL2_ae hMem (U [] t)

end ChaplyginBlowup.Acoustic
