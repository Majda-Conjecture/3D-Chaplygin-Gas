import ChaplyginBlowup.AcousticPressureFixedOrderBudget
import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! The fixed mass projection estimate in the physical time-Sobolev
norm. The fixed low norm on the right comes from the same pressure
equation, before the higher orders are estimated. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Variational

set_option maxHeartbeats 14500000 in
theorem exists_acousticPressure_Sobolev_bound :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T κ : ℝ} (hκ : 0 < κ) {ρ : ℝ → Space → ℝ} {n b m : ℕ}
      (hb : 4 ≤ b) (hbm : b ≤ m) (hmn : m ≤ n)
      {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ H S F),
    ∀ {D B₀ B₁ Bsup : ℝ}, 0 ≤ D → 0 < B₀ → 0 ≤ B₁ → 0 ≤ Bsup →
    (∀ᵐ z ∂labelSlabMeasure T, ‖densityOperator (ρ z.1) z.2‖ ≤ D) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖orderedDerivative (I.map axis) (densityOperator (ρ z.1)) z.2‖ ≤ Bsup) →
    (∀ᵐ t ∂timeMeasure T,
      let d (j : List Space) := orderedDerivative j (fun x => ρ t x-1)
      ContDiff ℝ ∞ (ρ t) ∧
      (∀ j : List Space, j.length ≤ m → MemLp (d j) 2 (volume : Measure Space)) ∧
      (∀ J : List (Fin 3), J.length ≤ b → lpNorm (d (J.map axis)) 2 volume ≤ B₀) ∧
      ∀ J : List (Fin 3), J.length ≤ m → lpNorm (d (J.map axis)) 2 volume ≤ B₁) →
    let F₀ := labelTimeSobolevNorm Y.raw b
    let F₁ := labelTimeSobolevNorm Y.raw m
    let R₀ := max 2 ((2:ℝ)^b*Bsup/κ)
    let L := R₀^(1+2*b)*((κ+D)*F₀/κ)
    let R := max 2 (K*(6:ℝ)^m*B₀/κ)
    let E := (κ+D)*F₁+K*(2:ℝ)^m*B₁*((3:ℝ)^(b+1)*L)
    labelTimeSobolevNorm Y.gradient m ≤ (2:ℝ)^m*(F₁+R^(1+2*(m-b))*(L+E/κ)) := by
  obtain ⟨K,hK,hPressure⟩ := exists_acousticPressure_fixedOrder_bound
  refine ⟨K,hK,?_⟩
  intro T κ hκ ρ n b m hb hbm hmn hρ H S F Y D B₀ B₁ Bsup hD hB₀ hB₁ hBsup hρD hDer
    hSob F₀ F₁ R₀ L R E
  let A (l : List Space) := spaceFirstSlabMultiplier (H l)
  have hA (l : List Space) {C : ℝ} (hC : 0 ≤ C) (hPoint : ∀ᵐ z ∂labelSlabMeasure T,
      ‖orderedDerivative l (densityOperator (ρ z.1)) z.2‖ ≤ C) :
      ‖A l‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro w
    obtain ⟨f,rfl⟩ := (spaceFirstSlabEquiv T).surjective w
    simp only [A,spaceFirstSlabMultiplier_apply,LinearIsometryEquiv.norm_map]
    exact (boundedL2Multiplier (H l)).le_of_opNorm_le (boundedL2Multiplier_norm_le (H l) hC hPoint) _
  have hA₀ : ‖A []‖ ≤ D := hA [] hD (by simpa only [orderedDerivative] using hρD)
  have hF₀ : 0 ≤ F₀ := labelTimeSobolevNorm_nonneg _ _
  have hF₁ : 0 ≤ F₁ := labelTimeSobolevNorm_nonneg _ _
  have hLow := acousticPressure_fixedBase_wordBound hκ (hbm.trans hmn) Y hD hBsup hF₀ hA₀
    (fun I hI hm => hA (I.map axis) hBsup (hDer I hI hm))
    (fun _ h => spatialWordMaximum_le_labelTimeSobolevNorm Y.raw h)
  have hL : 0 ≤ L := by dsimp only [L,R₀]; positivity
  have hP := hPressure hκ hb hbm hmn Y hD hB₀ hB₁ hL hF₁ hρD hLow
    (fun _ h => spatialWordMaximum_le_labelTimeSobolevNorm Y.raw h) hSob
  exact labelTimeSobolevNorm_le_of_wordMaximum Y.gradient m
    (by dsimp only [R,E]; positivity) hP

end ChaplyginBlowup.Acoustic
