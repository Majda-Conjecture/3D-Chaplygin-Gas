import ChaplyginBlowup.OuterManuscriptFiniteOrderCost
import ChaplyginBlowup.OuterDerivativeSchedule

/-! Read the manuscript's greatest admissible order and the uniform
frequency payment at a single Mach number. -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

open Acoustic

/-- Fix the manuscript's functions of the retained order and take one
small-Mach threshold. At that Mach number the actual layer frequencies
pay the finite costs at the greatest admissible orders, simultaneously
in the layer index. The local array size remains the one measured in
the construction of the selected layer. -/
theorem eventually_outerManuscript_uniform_frequency_schedule
    {D Cseed Cgeom Ccost δ : ℝ} (hD : 0 < D) (hSeed : 0 ≤ Cseed) (hGeom : 0 ≤ Cgeom)
    (hCost : 0 ≤ Ccost) (hδ : 0 < δ) (q₀ : ℕ)
    (Cq Lpkt Lform : ℕ → ℝ) (r : ℕ → ℕ)
    (hCq : ∀ q, 0 ≤ Cq q) (hPkt : ∀ q, 0 ≤ Lpkt q) (hForm : ∀ q, 0 ≤ Lform q) :
    let L := outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      2 ≤ z ∧ ∃ q : ℕ → ℕ, Monotone q ∧ Tendsto q atTop atTop ∧
        ∀ j, let y := (outerFastScale z j)^2
          let freq := outerLayerFrequency z j
          let cap := Real.sqrt (Real.sqrt (outerFastScale z j))
          q₀ ≤ q j ∧ L (q j) ≤ cap ∧ (∀ p, q₀ ≤ p → L p ≤ cap → p ≤ q j) ∧
          ∀ {Ξ Cj : ℝ}, 0 ≤ Ξ → 1 ≤ Cj → Real.log Cj ≤ Ccost*(L (q j)*Ξ) →
            Ξ ≤ Cgeom*(1+2*y^(7/16:ℝ)+Cseed*Real.log (z^4)+16*y^(1/2:ℝ)) →
            Cj ≤ freq^δ ∧ Real.exp (L (q j)*Ξ) ≤ freq^δ := by
  intro L
  let base := Cgeom*(19+4*Cseed)
  have hBase : 0 ≤ base := mul_nonneg hGeom (by linarith only [hSeed])
  have hLower := le_outerManuscriptFiniteOrderCost_order q₀ Cq Lpkt Lform r hCq hPkt hForm
  have hX := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have hZ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hX
  have hCap := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hZ)
  filter_upwards [hZ.eventually (eventually_ge_atTop 2), hCap.eventually (eventually_ge_atTop (L q₀)),
    hCap.eventually (eventually_ge_atTop ((Ccost+1)*base/δ))] with μ hz hStart hUniform
  intro z
  obtain ⟨q,hMono,hLimit,hOrder⟩ := exists_outerDerivativeSchedule hz q₀ L hLower hStart
  refine ⟨hz,q,hMono,hLimit,?_⟩
  intro j y freq cap
  obtain ⟨hq,hCapOrd,hGreatest⟩ := hOrder j
  refine ⟨hq,hCapOrd,hGreatest,?_⟩
  intro Ξ Cj hΞ hCj hCjcost hActual
  have hArray : Ξ ≤ base*y^(1/2:ℝ) := calc
    _ ≤ Cgeom*(1+2*y^(7/16:ℝ)+Cseed*Real.log (z^4)+16*y^(1/2:ℝ)) := hActual
    _ ≤ Cgeom*((19+4*Cseed)*y^(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (outer_seed_and_parent_array_cost (one_le_two.trans hz) hSeed j) hGeom
    _ = _ := by dsimp only [base]; ring
  have hL : 0 ≤ L (q j) := (Nat.cast_nonneg (α := ℝ) (q j)).trans (hLower (q j))
  exact outer_actual_frequency_pays_finite_costs (one_le_two.trans hz) hL hΞ hCj
    hCost hBase hδ hUniform hCapOrd hCjcost hArray

end ChaplyginBlowup.Seed
