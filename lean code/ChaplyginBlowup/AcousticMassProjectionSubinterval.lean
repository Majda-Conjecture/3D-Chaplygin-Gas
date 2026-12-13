import ChaplyginBlowup.AcousticFiniteMassProjectionIdentification
import ChaplyginBlowup.TimeL2OnSubinterval

/-! The physical mass projection on a short slab is the restriction of
the same whole-slab mass projection. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 4000000 in
theorem IsTimeMassGradientProjection.ae_onSubinterval {T b d κ : ℝ}
    (hb : 0 ≤ b) (hbd : b+d ≤ T) (hκ : 0 < κ)
    {ρ ρₛ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {hρₛ : ∀ s, MemLp (ρₛ s) ∞ (volume : Measure Space)}
    {Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2}
    {Qₛ : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2}
    (hQ : IsTimeMassGradientProjection ρ hρ Q)
    (hQₛ : IsTimeMassGradientProjection ρₛ hρₛ Qₛ)
    (hPositive : ∀ᵐ s ∂timeMeasure d, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρₛ s x)
    (hWeight : ∀ᵐ s ∂timeMeasure d, ρₛ s = ρ (b+s))
    (f : TimeL2 T SpatialL2) (fₛ : TimeL2 d SpatialL2)
    (hF : (fₛ : ℝ → SpatialL2) =ᵐ[timeMeasure d] fun s => f (b+s)) :
    (Qₛ fₛ : ℝ → SpatialL2) =ᵐ[timeMeasure d] fun s => Q f (b+s) := by
  let ν := (volume : Measure ℝ).restrict (Ioc b (b+d))
  have hLe : ν ≤ timeMeasure T := by
    apply Measure.restrict_mono
    · exact fun t ht => ⟨hb.trans_lt ht.1,ht.2.trans hbd⟩
    · exact le_rfl
  have hShift := measurePreserving_timeMeasure_add b d
  have hGlobal := hShift.quasiMeasurePreserving.ae (ae_mono hLe (hQ f))
  filter_upwards [hGlobal,hQₛ fₛ,hWeight,hPositive,hF] with s hG hS hWs hPos hs
  let A := spatialCoefficientL2 (densityOperator_memLp (hρ (b+s)))
  let B := spatialCoefficientL2 (densityOperator_memLp (hρₛ s))
  let W := gradientSpace (volume : Measure Space)
  have hAB (p : SpatialL2) : A p = B p := by
    apply Lp.ext
    filter_upwards [spatialCoefficientL2_ae (densityOperator_memLp (hρ (b+s))) p,
      spatialCoefficientL2_ae (densityOperator_memLp (hρₛ s)) p] with x hx hy
    change A p x = densityOperator (ρ (b+s)) x (p x) at hx
    change B p x = densityOperator (ρₛ s) x (p x) at hy
    rw [hx,hy,hWs]
  have hGEq : W.starProjection (A (Q f (b+s))) = W.starProjection (A (f (b+s))) := hG.2
  rw [hAB,hAB,← hs] at hGEq
  obtain ⟨V,_,_,_,_,hUnique⟩ := exists_unweightedMassGradientEquation (hρₛ s) hκ hPos (fₛ s)
  exact (hUnique _ hS.1 hS.2).trans (hUnique _ hG.1 hGEq).symm

end ChaplyginBlowup.Acoustic
