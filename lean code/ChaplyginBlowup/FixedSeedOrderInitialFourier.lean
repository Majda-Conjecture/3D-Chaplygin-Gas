import ChaplyginBlowup.OuterExactLayerHistory
import ChaplyginBlowup.OuterInitialFourierBudget

/-! The initial normal-data sum in Proposition 6.6. The seed-to-first
comparison is read at the fixed seed order on the singleton interval.
All later comparisons use the actual updates on their original windows. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The velocity and sound increments at time zero on these layers cost
at most one Mach square in total, at the manuscript's fixed order `p`.
The first window needs only its physical initial traces at that order. -/
theorem eventually_initial_fourier_on_fixed_seed_order {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ (layer : ∀ n, ExactOuterLayer μ z n) (p : ℕ) (q : ℕ → ℕ),
      p ≤ q 1 → Monotone q → (∀ j, 0 ≤ (layer (j+1)).target) →
      ∀ {K : ℝ} {cost : ℕ → ℝ}
        (_step : ∀ j, ExactOuterLayerUpdate (q (j+1)) K (cost (j+1))
          (layer (j+1)) (layer (j+2)))
        (V₀ : List Space → Trace 0 (HilbertSpatialL2 Space))
        (C₀ : List Space → Trace 0 (HilbertSpatialL2 ℝ)),
      (∀ t, HasSpatialWeakDerivativesTo p (fun l => V₀ l t)) →
      (∀ t, HasSpatialWeakDerivativesTo p (fun l => C₀ l t)) →
      (∀ t, (V₀ [] t : Space → Space) =ᵐ[volume] fun y =>
        (layer 1).flow.v t y-(layer 0).flow.v t y) →
      (∀ t, (C₀ [] t : Space → ℝ) =ᵐ[volume] fun y =>
        ((layer 1).flow.ρ t y)⁻¹-((layer 0).flow.ρ t y)⁻¹) →
      ‖spatialSobolevTraceSize V₀ p+spatialSobolevTraceSize C₀ p‖ ≤
        (outerLayerFrequency z 0)⁻¹ →
      ∃ (U G : ℕ → Fin 3 → Sobolev.SpatialL2) (P g : ℕ → Sobolev.SpatialL2),
        (∀ n i, (U n i : Space → ℂ) =ᵐ[volume] fun y =>
          ((((layer (n+1)).flow.v 0 y-(layer n).flow.v 0 y) i : ℝ) : ℂ)) ∧
        (∀ n i, Sobolev.IsWeightedTransform p (U n i) (G n i)) ∧
        (∀ n, (P n : Space → ℂ) =ᵐ[volume] fun y =>
          ((((layer (n+1)).flow.ρ 0 y)⁻¹-((layer n).flow.ρ 0 y)⁻¹ : ℝ) : ℂ)) ∧
        (∀ n, Sobolev.IsWeightedTransform p (P n) (g n)) ∧
        Summable (fun n => Real.sqrt (∑ i, ‖G n i‖^2)+‖g n‖) ∧
        (∑' n, (Real.sqrt (∑ i, ‖G n i‖^2)+‖g n‖)) ≤ μ^2 := by
  have grow := tendsto_rpow_neg_nhdsGT_zero
    (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  filter_upwards [grow.eventually (eventually_initial_fourier_increments_of_old_windows D),
    self_mem_nhdsWithin] with μ sum hμ
  intro z layer p q base orders windows K cost step V₀ C₀ weakV weakC repV repC first
  let τ : ℕ → ℝ
    | 0 => 0
    | j+1 => (layer (j+1)).target
  let k : ℕ → ℕ
    | 0 => p
    | j+1 => q (j+1)
  have hτ : ∀ n, 0 ≤ τ n
    | 0 => le_rfl
    | j+1 => windows j
  have hk : Monotone k := monotone_nat_of_le_succ fun n => by
    cases n with
    | zero => exact base
    | succ j => exact orders (Nat.le_succ (j+1))
  let V : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 Space)
    | 0 => V₀
    | j+1 => (step j).velocity
  let C : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 ℝ)
    | 0 => C₀
    | j+1 => (step j).sound
  have pay : (μ^(-1/D))^(-D) = μ := by
    rw [← Real.rpow_mul (le_of_lt (show 0 < μ from hμ)),
      show -1/D*(-D) = 1 by field_simp [hD.ne'],Real.rpow_one]
  have measured := sum τ hτ k hk (fun n => (layer n).flow.v 0) (fun n y => ((layer n).flow.ρ 0 y)⁻¹) V C
    (fun n => by cases n with
      | zero => exact weakV
      | succ j => exact (step j).velocitySpatial)
    (fun n => by cases n with
      | zero => exact weakC _
      | succ j => exact (step j).soundSpatial _)
    (fun n => by cases n with
      | zero => exact repV _
      | succ j => exact (step j).velocityRep _)
    (fun n => by cases n with
      | zero => exact repC _
      | succ j => exact (step j).soundRep _)
    (fun n => by cases n with
      | zero => exact first
      | succ j => exact (step j).historyBound)
  simpa only [pay] using measured

end ChaplyginBlowup.Acoustic
