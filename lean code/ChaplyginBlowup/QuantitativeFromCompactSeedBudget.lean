import ChaplyginBlowup.OuterInitialMachBudget
import ChaplyginBlowup.QuantitativeCompactFamily
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm

/-! Consume the seed-to-compact initial bound on the very compact flow
which has the prescribed first blow-up time. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup
open Acoustic TimeSobolev

/-- In the compact family the two measured seed components, the compact
initial data, the maximal-time construction and the lifespan bound all
use the same Mach number. The constants are chosen before it. -/
theorem quantitative_of_compact_seed_budget {m : ℕ} {η R D K A μseed : ℝ}
    (hη : 0 < η) (hR : 0 < R) (hD : 0 < D) (hm : (m:ℝ)/R ≤ η/(1+η))
    (hK : 0 < K) (hA : 0 ≤ A) (hμseed : 0 < μseed)
    (construct : ∀ μ : ℝ, 0 < μ → μ ≤ μseed → μ ≤ 1 →
      ∃ (u : Flow) (T : ℝ) (v : List Space → HilbertSpatialL2 Space) (c : List Space → HilbertSpatialL2 ℝ),
        let V (l : List Space) : Trace 1 (HilbertSpatialL2 Space) := ContinuousMap.const _ (v l)
        let C (l : List Space) : Trace 1 (HilbertSpatialL2 ℝ) := ContinuousMap.const _ (c l)
        let size := ‖spatialSobolevTraceSize V m‖+‖spatialSobolevTraceSize C m‖
        SolvesOn u T ∧ InitialDataConditions u.trace ∧
        dataSize m u.trace ≤ ENNReal.ofReal
          (K*(size+4*(outerLayerFrequency ((μ^(-1/D))^(1/4:ℝ)) 0)⁻¹)+μ^2/2) ∧
        u.SobolevRegularity m T ∧ EndpointState u T ∧ OriginBlowup u T ∧ T ≤ μ⁻¹ ∧
        size ≤ A*(μ*(μ^(-1/R))^(m:ℝ)+μ^2)) : Quantitative m η := by
  obtain ⟨B,μ₀,hB,hμ₀,hμ₁,bound⟩ := exists_uniform_compact_initial_budget hη hR hD hm hK hA
  apply quantitative_of_compact_family hη hB (lt_min hμ₀ hμseed)
  intro μ hμ hSmall
  have hμBudget := hSmall.trans (min_le_left _ _)
  obtain ⟨u,T,v,c,hu,hData,hCost,hReg,hEnd,hBlow,hTime,hSeed⟩ :=
    construct μ hμ (hSmall.trans (min_le_right _ _)) (hμBudget.trans hμ₁)
  exact ⟨u,T,hu,hData,hCost.trans (ENNReal.ofReal_le_ofReal (bound hμ hμBudget hSeed)),hReg,hEnd,hBlow,hTime⟩

end ChaplyginBlowup
