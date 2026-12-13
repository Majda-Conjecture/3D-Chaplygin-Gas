import ChaplyginBlowup.RealReferenceFromFiniteUpdates
import ChaplyginBlowup.ReferenceVelocityEndpointSeriesOnExactHistory

/-! Section 6.6 supplies all endpoint series witnesses on the same chosen history,
with its origin blowup and its original real-order Fourier initial budget. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ZeroAtInfty ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev Seed

/-- The selected history produces a unique physical endpoint. The seed,
the singular time and the real-order Fourier data belong to that history. -/
theorem eventually_real_reference_with_endpoint_series
    {s η D A Krad Kshear Kstate : ℝ} (hs : 0 < s) (hη : 0 < η) (hD : 0 < D)
    (hA : 0 ≤ A) (hRad : 0 < Krad) (hState : 0 ≤ Kstate)
    (m q₀ : ℕ) (hsm : s ≤ (m:ℝ)) (hStart : max 3 m ≤ q₀)
    (costOrder : ℕ → ℝ) (hOrder : ∀ q : ℕ, (q:ℝ) ≤ costOrder q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ h : FiniteOuterConstruction m μ z Krad Kshear Kstate q₀ costOrder,
      let seed := (h.layer 0 h.seed).flow
      ∀ Bv Bc : ℝ, (∀ i : Fin 3, HasNormAtMost s (fun x : Space => seed.v 0 x i) Bv) →
        HasNormAtMost s (fun x : Space => (seed.ρ 0 x)⁻¹-1) Bc →
        3*Bv+Bc ≤ A*μ^(1/(1+η):ℝ) →
      ∃ (history : ∀ n, h.History n) (w : Flow) (T : ℝ) (e : EndpointPair T)
        (V : ℕ → C(Icc (0:ℝ) T, C₀(Space,Space))),
        let L (n : ℕ) := h.layer n (history n)
        history 0 = h.seed ∧ (∀ n, h.previous n (history (n+1)) = history n) ∧
        (∀ n, Nonempty (ExactOuterLayerUpdate (outerManuscriptDerivativeOrder z q₀ costOrder n)
          Kshear (outerLayerRadialCost Krad z n) (L n) (L (n+1)))) ∧
        StrictMono (fun n => (L n).target) ∧ Tendsto (fun n => (L n).target) atTop (𝓝 T) ∧
        (∀ t ∈ Ico 0 T, ∀ x, Tendsto (fun n => (L n).flow.v t x) atTop (𝓝 (w.v t x)) ∧
          Tendsto (fun n => (L n).flow.ρ t x) atTop (𝓝 (w.ρ t x))) ∧
        (∀ n, μ*outerShearSize z (n+1)/4 ≤ ‖curl (w.v (L (n+1)).target) 0‖) ∧
        SolvesOn w T ∧ EndpointState w T ∧ OriginBlowup w T ∧ curl w.trace.v 0 ≠ 0 ∧ T ≤ μ⁻¹ ∧
        (∀ j, MemLp (iteratedFDeriv ℝ j w.trace.v) 2 (volume : Measure Space)) ∧
        (∀ j, MemLp (iteratedFDeriv ℝ j (fun x => w.trace.ρ x-1)) 2 (volume : Measure Space)) ∧
        e.restrictsTo w ∧ (∀ other : EndpointPair T, other.restrictsTo w → other = e) ∧
        (∀ t : Icc (0:ℝ) T, ‖e.1 t‖ ≤ 1) ∧
        (∀ (t : Icc (0:ℝ) T) x, 1/2 ≤ 1+e.2 t x ∧ 1+e.2 t x ≤ 3/2) ∧
        (∀ n t x, V n t x = (L n).flow.v t x) ∧
        (∀ t x, V 0 t x = seed.v t x) ∧
        Summable (fun n => ‖V (n+1)-V n‖) ∧ (∑' n, ‖V (n+1)-V n‖) ≤ μ^2 ∧
        HasSum (fun n => V (n+1)-V n) (e.1-V 0) ∧
        (∀ t : Icc (0:ℝ) T, e.1 t = V 0 t + ∑' n, (V (n+1) t - V n t)) ∧
        ∃ (U G : Fin 3 → Sobolev.SpatialL2) (p g : Sobolev.SpatialL2),
          (∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((w.trace.v x i : ℝ) : ℂ)) ∧
          (∀ i, IsWeightedTransform s (U i) (G i)) ∧
          ((p : Space → ℂ) =ᵐ[volume] fun x => ((w.trace.ρ x-1 : ℝ) : ℂ)) ∧
          IsWeightedTransform s p g ∧
          Real.sqrt (∑ i, ‖G i‖^2)+‖g‖ ≤ B*μ^(1/(1+η):ℝ) := by
  obtain ⟨B, hB, reference⟩ := eventually_real_reference_from_finite_updates
    (Kshear := Kshear) hs hη hD hA hRad hState m q₀ hsm hStart costOrder hOrder
  refine ⟨B, hB, ?_⟩
  filter_upwards [reference, eventually_reference_velocity_series_on_exact_history hD hRad]
    with μ readReference readSeries
  intro z h seed Bv Bc initV initC seedBudget
  obtain ⟨history, w, T, hSeed, previous, updates, increasing, times, pointwise, peaks, solves,
    endpoint, blowup, initialVorticity, lifespan, regV, regR, fourier⟩ :=
    readReference h Bv Bc initV initC seedBudget
  let L (n : ℕ) := h.layer n (history n)
  have seedTime : (L 0).target = 0 := by
    change (h.layer 0 (history 0)).target = 0
    rw [hSeed]
    exact h.seedFrame.target
  obtain ⟨e, represents, capV, capR, unique⟩ :=
    (endpointState_iff_unique_extension_with_uniform_bound solves.positiveTime).mp endpoint
  obtain ⟨V, stages, summable, budget, sum, atTime⟩ := readSeries L
    (outerManuscriptDerivativeOrder z q₀ costOrder) Kshear T w seedTime updates times
    (fun t ht x => (pointwise t ht x).1) e represents
  have first (t : Icc (0:ℝ) T) (x : Space) : V 0 t x = seed.v t x := by
    rw [stages]
    change (h.layer 0 (history 0)).flow.v t x = (h.layer 0 h.seed).flow.v t x
    rw [hSeed]
  exact ⟨history, w, T, e, V, hSeed, previous, updates, increasing, times, pointwise, peaks,
    solves, endpoint, blowup, initialVorticity, lifespan, regV, regR, represents,
    unique, capV, capR, stages, first, summable, budget, sum, atTime, fourier⟩

end ChaplyginBlowup.Acoustic
