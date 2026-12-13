import ChaplyginBlowup.SymmetricSlabForcedGevrey
import ChaplyginBlowup.SeedMeanScaledSourceBound
import ChaplyginBlowup.SpatialWeakCoordinateWords

/-! Construct the zero-initial-data mean on the actual closed slab.
The state is O(μ) on times t with μ t bounded, from the O(μ²) source. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Seed TimeSobolev Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Op" => (H →L[ℝ] H)

set_option maxHeartbeats 6800000 in
theorem exists_seedMean_slowTime_of_source {T τ μ r k B₀ G C : ℝ}
    (S : SymmetricSlabCoefficients T AcousticFibre) (hT : 0 ≤ T) (hμ : 0 < μ)
    (hτ : μ*T ≤ τ) (hr : 0 < r) (hk : 0 ≤ k) (hB₀ : 0 ≤ B₀) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hGrowth : S.energyGrowth+B₀*μ ≤ C*μ)
    (A : ℝ → Fin 3 → List Space → Op) (B : ℝ → List Space → Op)
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i) (hB₁ : ∀ t, B t [] = S.lower t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i j e {u w}, IsSpatialWeakDerivative e u w →
      IsSpatialWeakDerivative e (A t i j u) (A t i j w+A t i (e::j) u))
    (hB : ∀ t ∈ Icc 0 T, ∀ j e {u w}, IsSpatialWeakDerivative e u w →
      IsSpatialWeakDerivative e (B t j u) (B t j w+B t (e::j) u))
    (F : List (Fin 3) → Trace T H)
    (hF : ∀ t l i, IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t)) :
    let I := Icc (0:ℝ) T
    let ρ (t : ℝ) := r*Real.exp (-(k*μ)*t)
    (∀ N (t : I),
      (∑ i, (ρ t)⁻¹*∑ m ∈ range (N+1), seedGevreyWeight (ρ t) m*
        (if m=0 then 0 else coordinateWordSum (fun l : List (Fin 3) => ‖A t i (l.map axis)‖) m)) ≤ k*μ ∧
      seedWordPartial (ρ t) N (fun l => B t (l.map axis)) ≤ B₀*μ ∧
      seedWordPartial (ρ t) N (fun l => F l t) ≤ G*μ^2) →
    ∃ U : List (Fin 3) → Trace T H,
      (∀ l, U l (leftEndpoint hT) = 0) ∧
      (∀ t l i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t)) ∧
      (∀ t : I, HasDerivWithinAt (traceExtension hT (U []))
        ((∑ i, S.principalOperator t i (U [i] t))+S.lower t (U [] t)+F [] t) I t) ∧
      ∀ N (t : I), r*Real.exp (-k*τ) ≤ ρ t ∧
        seedWordPartial (ρ t) N (fun l => U l t) ≤ (G*τ*Real.exp (C*τ))*μ := by
  intro I ρ hBudget
  let Fc (l : List Space) := traceExtension hT (coordinateJetEvaluation l F)
  have hCont (l : List Space) : Continuous (Fc l) :=
    (coordinateJetEvaluation l F).continuous.comp continuous_projIcc
  have hWeak (t : ℝ) (ht : t ∈ I) (l : List Space) (e : Space) :
      IsSpatialWeakDerivative e (Fc l t) (Fc (e::l) t) := by
    let s : I := ⟨t,ht⟩
    simpa only [Fc,traceExtension,projIcc_of_mem hT ht,coordinateJetEvaluation_trace_apply] using
      coordinateJetEvaluation_weakDerivative (fun j => F j s) (hF s) l e
  have hZero (l : List Space) (e : Space) : IsSpatialWeakDerivative e (0:H) 0 := by
    intro φ
    simp
  have hStart (N : ℕ) : seedWordPartial r N (fun _ => (0:H)) ≤ 0 := by
    simp [seedWordPartial,coordinateWordSum]
  obtain ⟨U,hU0,hUw,hUt,hU⟩ := S.exists_forced_gevrey_solution hT hr (mul_nonneg hk hμ.le)
    (mul_nonneg hB₀ hμ.le) (mul_nonneg hG (sq_nonneg μ)) le_rfl A B hA₀ hB₁ hA hB
    Fc (hCont []).continuousOn hWeak (fun _ => 0) hZero hStart (fun N t ht => by
      simpa only [Fc,traceExtension,projIcc_of_mem hT ht,coordinateJetEvaluation_map_axis]
        using hBudget N ⟨t,ht⟩)
  refine ⟨U,hU0,hUw,?_,?_⟩
  · intro t
    simpa only [Fc,traceExtension,projIcc_of_mem hT t.property,coordinateJetEvaluation_nil] using hUt t
  · intro N t
    have hTime : μ*(t:ℝ) ≤ τ := (mul_le_mul_of_nonneg_left t.property.2 hμ.le).trans hτ
    constructor
    · have h : -k*τ ≤ -(k*μ)*(t:ℝ) := by
        rw [neg_mul,neg_mul,mul_assoc]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hTime hk)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hr.le
    · have hS := mean_slowTime_mach_bound hμ t.property.1 hTime (le_refl (0:ℝ)) hG hC hGrowth
      simpa only [zero_mul,zero_add] using (hU N t).trans (by simpa only [zero_mul,zero_add] using hS)

end ChaplyginBlowup.SymmetricSlabCoefficients
