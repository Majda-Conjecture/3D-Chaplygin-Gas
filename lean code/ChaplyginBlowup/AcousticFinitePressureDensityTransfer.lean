import ChaplyginBlowup.AcousticFinitePressureData
import ChaplyginBlowup.AcousticPressureCommutatorIdentity

/-! Changing the extension of the density at times outside the slab
preserves all of the actual ordered pressure fields. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 8000000 in
/-- Transfer a pressure datum across an almost-everywhere equality of
whole spatial density slices. The raw source, potential and projected
gradient keep their original representatives. -/
theorem AcousticFinitePressureSpatialData.exists_of_ae_eq_density
    {T κ : ℝ} {n : ℕ} {ρ ρ' : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {A : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ A S F)
    (hEq : ρ =ᵐ[timeMeasure T] ρ') (hρ' : ∀ t, MemLp (ρ' t) ∞ (volume : Measure Space)) :
    ∃ (A' : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ' z.1)) z.2) ∞ (labelSlabMeasure T))
      (Z : AcousticFinitePressureSpatialData T n κ ρ' hρ' A' S F),
      Z.potential = Y.potential ∧ Z.raw = Y.raw ∧ Z.gradient = Y.gradient := by
  let Fρ (r : ℝ → Space → ℝ) (l : List Space) (z : SpaceTime) :=
    orderedDerivative l (densityOperator (r z.1)) z.2
  let τ := timeMeasure T
  have hCoeff (l : List Space) : Fρ ρ l =ᵐ[labelSlabMeasure T] Fρ ρ' l := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hEq] with z hz
    exact congrArg (fun r => orderedDerivative l (densityOperator r) z.2) hz
  let A' (l : List Space) (hl : l.length ≤ n) : MemLp (Fρ ρ' l) ∞ (labelSlabMeasure T) :=
    (memLp_congr_ae (hCoeff l)).mp (A l hl)
  have hMult : piolaSlabMultiplierTo n A = piolaSlabMultiplierTo n A' := by
    funext l
    by_cases hl : l.length ≤ n
    · simp only [piolaSlabMultiplierTo,dif_pos hl]
      apply ContinuousLinearMap.ext
      intro u
      apply (slabSpatialSlices T).symm.injective
      apply Lp.ext
      filter_upwards [spaceFirstSlabMultiplier_slices_ae (A l hl) u,
        spaceFirstSlabMultiplier_slices_ae (A' l hl) u,hEq] with t ht ht' he
      apply Lp.ext
      filter_upwards [ht,ht'] with x hx hx'
      have hPoint := congrArg (fun r : Space → ℝ =>
        (orderedDerivative l (densityOperator r) x) ((slabSpatialSlices T).symm u t x)) he
      exact hx.trans (hPoint.trans hx'.symm)
    · simp only [piolaSlabMultiplierTo,dif_neg hl]
  have hSlice {r s : Space → ℝ} (he : r = s) (hr : MemLp r ∞ (volume : Measure Space))
      (hs : MemLp s ∞ (volume : Measure Space)) :
      spatialCoefficientL2 (densityOperator_memLp hr) = spatialCoefficientL2 (densityOperator_memLp hs) := by
    subst s
    rfl
  let Z : AcousticFinitePressureSpatialData T n κ ρ' hρ' A' S F := {
    potential := Y.potential
    raw := Y.raw
    gradient := Y.gradient
    potential_base := Y.potential_base
    raw_base := Y.raw_base
    raw_spatial := Y.raw_spatial
    gradient_spatial := Y.gradient_spatial
    sobolev := Y.sobolev
    gradient_integrable := Y.gradient_integrable
    gradient_represents := Y.gradient_represents
    potential_spatial := Y.potential_spatial
    density_equation := by
      intro l hl
      dsimp only
      rw [← hMult]
      refine ⟨(Y.density_equation l hl).1,?_⟩
      filter_upwards [(Y.density_equation l hl).2,hEq] with t ht he
      rw [← hSlice he (hρ t) (hρ' t)]
      exact ht
  }
  exact ⟨A',Z,rfl,rfl,rfl⟩

end ChaplyginBlowup.Acoustic
