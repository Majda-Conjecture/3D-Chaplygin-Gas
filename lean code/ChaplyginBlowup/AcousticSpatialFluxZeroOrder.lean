import ChaplyginBlowup.AcousticSpatialFluxPair
import ChaplyginBlowup.SpatialMollifierSupport
import ChaplyginBlowup.SpatialFluxCommutatorTimeL2

/-! Strong convergence of the undifferentiated spatial commutator
for the original acoustic fluxes on a common spatial support. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology Pointwise

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Fibre" => WithLp 2 (ℝ × Space)
local notation "L²" => HilbertSpatialL2 Fibre

set_option maxHeartbeats 2200000 in
private theorem acousticFluxPair_cutMultiplierData {T : ℝ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ 1 c) (hn : ∀ z, c z ≠ 0) (hv : ContDiff ℝ 1 v)
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hχK : HasCompactSupport χ) :
    let B (t : ℝ) (x : Space) := χ x • acousticFluxPairMap (c (t,x)) (v (t,x))
    ∃ hB : ∀ t, MemLp (B t) ∞ (volume : Measure Space),
      ContinuousOn (fun t => spatialCoefficientL2 (hB t)) (Icc 0 T) := by
  intro B
  have hFlux := (acousticFluxPairMap_contDiff hc hn hv).continuous
  have hB (t : ℝ) : MemLp (B t) ∞ (volume : Measure Space) := by
    have hF : Continuous (fun x : Space => acousticFluxPairMap (c (t,x)) (v (t,x))) :=
      hFlux.comp (continuous_const.prodMk continuous_id)
    have hC : Continuous (B t) := hχ.continuous.smul hF
    have hs : HasCompactSupport (B t) :=
      hχK.smul_right (f' := fun x : Space => acousticFluxPairMap (c (t,x)) (v (t,x)))
    exact hC.memLp_of_hasCompactSupport (μ := (volume : Measure Space)) (p := ∞) hs
  let A (z : SpaceTime) := B z.1 z.2
  have hAc : ContinuousOn A (Icc 0 T ×ˢ tsupport χ) :=
    ((hχ.continuous.comp continuous_snd).smul hFlux).continuousOn
  have hAs (t : ℝ) (_ : t ∈ Icc 0 T) (x : Space) (hx : x ∉ tsupport χ) : A (t,x) = 0 := by
    change χ x • acousticFluxPairMap (c (t,x)) (v (t,x)) = 0
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact zero_smul ℝ (acousticFluxPairMap (c (t,x)) (v (t,x)))
  exact ⟨hB,continuousOn_spatialCoefficientL2_of_common_support
    (A := A) isCompact_Icc hχK.isCompact hAc hAs hB⟩

set_option maxHeartbeats 2200000 in
/-- The ordinary zero-order error is the same original coefficient
commutator, with no residual contribution from the auxiliary spatial cutoff. -/
theorem acousticFluxPair_commutator_timeL2_zero_of_common_support {T : ℝ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (hc : ContDiff ℝ 1 c)
    (hn : ∀ z, c z ≠ 0) (hv : ContDiff ℝ 1 v)
    (hA : ∀ t, MemLp (fun x => acousticFluxPairMap (c (t,x)) (v (t,x))) ∞ (volume : Measure Space))
    {S : Set Space} (hS : IsCompact S) (u : TimeL2 T L²)
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, x ∉ S → u t x = 0) :
    let A t := spatialCoefficientL2 (hA t)
    let J (n : ℕ) := spatialMollifier (K := Fibre) n
    ∃ E : ℕ → TimeL2 T L²,
      (∀ n, ∀ᵐ t ∂timeMeasure T, E n t = J n (A t (u t)) - A t (J n (u t))) ∧
      Tendsto E atTop (𝓝 0) := by
  intro A J
  obtain ⟨χ,hχ,hχK,hOne⟩ := exists_spatialMollifierCoefficientCutoff hS
  let B (t : ℝ) (x : Space) := χ x • acousticFluxPairMap (c (t,x)) (v (t,x))
  obtain ⟨hB,hMc⟩ := acousticFluxPair_cutMultiplierData (T := T) hc hn hv (hχ.of_le (by simp)) hχK
  let M (t : ℝ) := spatialCoefficientL2 (hB t)
  obtain ⟨E,hE,hLim⟩ := spatialMollifier_commutator_timeL2_zero M hMc u
  refine ⟨E,?_,hLim⟩
  intro n
  filter_upwards [hE n,hu] with t ht hu₀
  apply ht.trans
  symm
  apply spatialMollifier_coefficientError_eq_of_support n (hA t) (hB t) _ (u t) hu₀
  intro x hx
  change acousticFluxPairMap (c (t,x)) (v (t,x)) = χ x • acousticFluxPairMap (c (t,x)) (v (t,x))
  rw [hOne x hx]
  exact (one_smul ℝ (acousticFluxPairMap (c (t,x)) (v (t,x)))).symm

end ChaplyginBlowup.Acoustic
