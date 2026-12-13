import ChaplyginBlowup.AcousticSpatialFluxSobolevSource
import ChaplyginBlowup.AcousticOriginalSpatialFluxMollifier
import ChaplyginBlowup.AcousticSpatialFluxZeroOrder

/-! The true ordinary source contributed by the spatial regularization
of both original acoustic fluxes. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Fibre" => WithLp 2 (ℝ × Space)

set_option maxHeartbeats 1700000 in
/-- Keep the original two fluxes through the pure spatial convolution. The
same scalar error gives the homogeneous potential of its actual gradient
and the same vector error gives the ordinary pressure source. -/
theorem acousticFluxPair_mollificationError_sobolev_of_common_support {T : ℝ} (hT : 0 ≤ T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (hc : ContDiff ℝ 1 c)
    (hn : ∀ z, c z ≠ 0) (hv : ContDiff ℝ 1 v)
    (hA : ∀ t, MemLp (fun x => acousticFluxPairMap (c (t,x)) (v (t,x))) ∞ (volume : Measure Space))
    {S : Set Space} (hS : IsCompact S) (u : TimeL2 T EnergySpace)
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, x ∉ S → u t x = 0) :
    let τ := timeMeasure T
    let A t := spatialCoefficientL2 (hA t)
    let J (n : ℕ) := spatialMollifier (K := Fibre) n
    let B := productL2Slices (E := Fibre) (μ := τ) (ν := (volume : Measure Space))
    ∃ (E : ℕ → TimeL2 T EnergySpace) (D : Fin 3 → ℕ → TimeL2 T EnergySpace),
      (∀ n, ∀ᵐ t ∂τ, E n t = J n (A t (u t)) - A t (J n (u t))) ∧
      (∀ n i, ∀ᵐ t ∂τ, IsSpatialWeakDerivative (axis i) (E n t) (D i n t)) ∧
      (∀ n, (⟨fun z => ∑ i : Fin 3, (B.symm (D i n) z).snd i,
        fun z => WithLp.toLp 2 (fun i : Fin 3 => (B.symm (D i n) z).fst),
        fun z => (B.symm (E n) z).fst⟩ : Variables ℝ).Sobolev τ) ∧
      Tendsto E atTop (𝓝 0) ∧ (∀ i, Tendsto (D i) atTop (𝓝 0)) := by
  intro τ A J B
  have hEData : ∃ E : ℕ → TimeL2 T EnergySpace,
      (∀ n, ∀ᵐ t ∂τ, E n t = J n (A t (u t)) - A t (J n (u t))) ∧ Tendsto E atTop (𝓝 0) :=
    acousticFluxPair_commutator_timeL2_zero_of_common_support (T := T) hc hn hv hA hS u hu
  obtain ⟨E,hE,hE₀⟩ := hEData
  have hDData (i : Fin 3) : ∃ D : ℕ → TimeL2 T EnergySpace,
      (∀ n, ∀ᵐ t ∂τ, IsSpatialWeakDerivative (axis i) (J n (A t (u t)) - A t (J n (u t))) (D n t)) ∧
      Tendsto D atTop (𝓝 0) :=
    acousticFluxPair_derivative_timeL2_zero_of_common_support (T := T) hT hc hn hv hA hS (axis i) u hu
  choose D hD hD₀ using hDData
  have hd (n : ℕ) (i : Fin 3) : ∀ᵐ t ∂τ, IsSpatialWeakDerivative (axis i) (E n t) (D i n t) := by
    filter_upwards [hE n,hD i n] with t ht hdt
    rw [ht]
    exact hdt
  refine ⟨E,D,hE,hd,?_,hE₀,hD₀⟩
  intro n
  exact spatialFluxError_sobolevSource (T := T) (E n) (fun i => D i n) (hd n)

end ChaplyginBlowup.Acoustic
