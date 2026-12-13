import ChaplyginBlowup.AcousticOrderedWeak
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A weak balance of smooth fields gives the same pointwise equation
on the interior of the physical time slab. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem WeakBalanceOn.eqOn_smooth {I : Set ℝ} (hI : IsOpen I)
    {u b : SpaceTime → ℝ} {A : SpaceTime → Space}
    (hu : ContDiffOn ℝ ∞ u (I ×ˢ (univ : Set Space)))
    (hA : ContDiffOn ℝ ∞ A (I ×ˢ (univ : Set Space)))
    (hb : ContinuousOn b (I ×ˢ (univ : Set Space)))
    (h : WeakBalanceOn I u A b) :
    EqOn (timePartial u) (fun z => spatialDivergence A z + b z) (I ×ˢ (univ : Set Space)) := by
  let O := I ×ˢ (univ : Set Space)
  have hO : IsOpen O := hI.prod isOpen_univ
  let b₀ (z : SpaceTime) := timePartial u z - spatialDivergence A z
  have hb₀ : ContinuousOn b₀ O :=
    ((directional_contDiffOn hO ((1,0) : SpaceTime) hu).sub
      (spatialDivergence_contDiffOn hO hA)).continuousOn
  have h₀ : WeakBalanceOn I u A b₀ :=
    WeakBalanceOn.of_smooth hI hu hA (fun z _ => by dsimp [b₀]; ring)
  let r (z : SpaceTime) := b z - b₀ z
  have hr : ContinuousOn r O := hb.sub hb₀
  have htest (φ : SpaceTime → ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
      (hs : tsupport φ ⊆ O) : (∫ z, φ z • r z) = 0 := by
    have hsI : tsupport φ ⊆ Prod.fst ⁻¹' I := fun z hz => (hs hz).1
    obtain ⟨hint,hzero⟩ := h φ hφ hK hsI
    obtain ⟨hint₀,hzero₀⟩ := h₀ φ hφ hK hsI
    have he : (fun z => φ z • r z) = fun z => balanceTest u A b φ z - balanceTest u A b₀ φ z := by
      funext z
      simp only [r,balanceTest,smul_eq_mul]
      ring
    rw [he,integral_sub hint hint₀,hzero,hzero₀,sub_zero]
  have hAE : r =ᵐ[volume.restrict O] (0 : SpaceTime → ℝ) :=
    (ae_restrict_iff' hO.measurableSet).2
      (hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hr.locallyIntegrableOn hO.measurableSet) htest)
  have hz₀ := Measure.eqOn_open_of_ae_eq hAE hO hr continuousOn_const
  intro z hz
  have hzr : b z - b₀ z = 0 := hz₀ hz
  dsimp [b₀] at hzr
  change timePartial u z = spatialDivergence A z + b z
  linarith

end ChaplyginBlowup.Acoustic
