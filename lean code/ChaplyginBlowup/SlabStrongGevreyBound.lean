import ChaplyginBlowup.SymmetricSlabForcedGevrey
import ChaplyginBlowup.SlabStrongUniqueness
import ChaplyginBlowup.SpatialWeakCoordinateWords

/-! The forced Gevrey estimate applies to an already identified strong
solution. Uniqueness transfers the estimate to its complete family of
actual spatial derivatives. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic Seed TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 7400000 in
theorem strongTrace_gevrey_le {T r κ B₀ G M₀ : ℝ} (S : SymmetricSlabCoefficients T K)
    (hT : 0 ≤ T) (hr : 0 < r) (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀) (hG : 0 ≤ G) (hM₀ : 0 ≤ M₀)
    (A : ℝ → Fin 3 → List Space → L² →L[ℝ] L²)
    (B : ℝ → List Space → L² →L[ℝ] L²)
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i) (hB₁ : ∀ t, B t [] = S.lower t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (A t i j w) (A t i j v + A t i (e::j) w))
    (hB : ∀ t ∈ Icc 0 T, ∀ j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (B t j w) (B t j v + B t (e::j) w))
    (U F : Word → Trace T L²)
    (hUW : ∀ t l i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t))
    (hFW : ∀ t l i, IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t))
    (hUt : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (U []))
      ((∑ i, S.principalOperator t i (U [i] t)) + S.lower t (U [] t) + F [] t) (Icc 0 T) t)
    (hU₀ : ∀ N, seedWordPartial r N (fun l => U l (leftEndpoint hT)) ≤ M₀) :
    let ρ (t : ℝ) := r*Real.exp (-κ*t)
    (∀ N (t : Icc (0:ℝ) T),
      (∑ i, (ρ t)⁻¹*∑ m ∈ range (N+1), seedGevreyWeight (ρ t) m *
        (if m = 0 then 0 else coordinateWordSum (fun l : Word => ‖A t i (l.map axis)‖) m)) ≤ κ ∧
      seedWordPartial (ρ t) N (fun l => B t (l.map axis)) ≤ B₀ ∧
      seedWordPartial (ρ t) N (fun l => F l t) ≤ G) →
    ∀ N (t : Icc (0:ℝ) T), seedWordPartial (ρ t) N (fun l => U l t) ≤
      (M₀+G*(t:ℝ))*Real.exp ((S.energyGrowth+B₀)*(t:ℝ)) := by
  intro ρ hBudget
  let Fc (l : List Space) := traceExtension hT (coordinateJetEvaluation l F)
  let x (l : List Space) := coordinateJetEvaluation l (fun j => U j (leftEndpoint hT))
  have hF (l : List Space) : Continuous (Fc l) :=
    (coordinateJetEvaluation l F).continuous.comp continuous_projIcc
  have hFw (t : ℝ) (ht : t ∈ Icc 0 T) (l : List Space) (e : Space) :
      IsSpatialWeakDerivative e (Fc l t) (Fc (e::l) t) := by
    let s : Icc (0:ℝ) T := ⟨t,ht⟩
    simpa only [Fc,traceExtension,projIcc_of_mem hT ht,coordinateJetEvaluation_trace_apply] using
      coordinateJetEvaluation_weakDerivative (fun j => F j s) (hFW s) l e
  have hX (l : List Space) (e : Space) : IsSpatialWeakDerivative e (x l) (x (e::l)) :=
    coordinateJetEvaluation_weakDerivative _ (hUW (leftEndpoint hT)) l e
  have hX₀ (N : ℕ) : seedWordPartial r N (fun l => x (l.map axis)) ≤ M₀ := by
    simpa only [x,coordinateJetEvaluation_map_axis] using hU₀ N
  obtain ⟨W,hW₀,hWW,hWt,hBound⟩ :=
    S.exists_forced_gevrey_solution hT hr hκ hB₀ hG hM₀ A B hA₀ hB₁ hA hB
      Fc (hF []).continuousOn hFw x hX hX₀ (fun N t ht => by
        simpa only [Fc,traceExtension,projIcc_of_mem hT ht,coordinateJetEvaluation_map_axis] using
          hBudget N ⟨t,ht⟩)
  have hW : W [] = U [] := by
    apply S.trace_eq_of_sameStrongData hT (W []) (U []) (fun i => W [i]) (fun i => U [i]) (F [])
    · simpa only [x,coordinateJetEvaluation_map_axis] using hW₀ []
    · intro t i
      exact hWW t [] i
    · intro t i
      exact hUW t [] i
    · intro t
      simpa only [Fc,traceExtension,projIcc_of_mem hT t.property,coordinateJetEvaluation_nil] using hWt t
    · exact hUt
  have he (l : Word) : ∀ t : Icc (0:ℝ) T, W l t = U l t := by
    induction l with
    | nil => exact fun t => congrArg (fun V : Trace T L² => V t) hW
    | cons i l ih =>
      intro t
      have hw := hWW t l i
      rw [ih t] at hw
      exact hw.unique (hUW t l i)
  intro N t
  simpa only [he] using hBound N t

end ChaplyginBlowup.SymmetricSlabCoefficients
