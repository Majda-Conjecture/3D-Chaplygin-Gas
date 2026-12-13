import ChaplyginBlowup.PiolaCommutatorCoefficientBounds

/-! The differentiated kinetic and drift terms stay in the fixed Piola
equation. The projected backward integral retains its T/π bound for the
drift and both differentiated sources. The fixed-space organization
follows the periodic Euler projected inverse at revision fd3a158. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6000000 in
theorem piolaProjectedSpatialDerivative_le {T κ : ℝ} (hT : 0 < T) (n : ℕ)
    {G D : List Space → SpaceTime → Space →L[ℝ] Space}
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
    (u : List Space → spaceFirstL2 T) {l : List Space} (hl : l.length ≤ n) (g f : spaceFirstL2 T) :
    let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
    let W := slabSpatialPiolaSubspace hT
    let C := spatialWeakCommutator (piolaSpatialOperatorsTo hT.le n hG hD) u l
    κ*‖u l‖ ≤ ‖W.starProjection (g+I f-C)‖ →
    κ*‖u l‖ ≤
      ‖g-spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l‖+
      (T/Real.pi)*‖f-spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l‖ := by
  intro I W C h
  let g' := g-spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l
  let f' := f-spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l
  have hEq : g+I f-C = g'+I f' := by
    dsimp only [C,g',f']
    rw [piolaSpatialOperatorsTo_commutator_eq hT.le n hG hD u hl,map_sub]
    change g+I f-(_+I _) = _+(I f-I _)
    abel
  rw [hEq,map_add] at h
  exact (h.trans (norm_add_le _ _)).trans
    (add_le_add (W.norm_starProjection_apply_le _) (norm_slabPiolaProjection_backwardIntegral_le hT f'))

end ChaplyginBlowup.Acoustic
