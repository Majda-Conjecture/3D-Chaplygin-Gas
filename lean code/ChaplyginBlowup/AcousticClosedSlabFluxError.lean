import ChaplyginBlowup.AcousticClosedSlabFluxCoefficient
import ChaplyginBlowup.AcousticOriginalSpatialFluxSource

/-! The actual scalar and vector commutators tend to zero for the finite
closed-slab coefficient, with no smooth time extension of the solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology Pointwise

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Fibre" => WithLp 2 (ℝ × Space)
local notation "L²" => HilbertSpatialL2 Fibre

set_option maxHeartbeats 3800000 in
/-- The original flux commutator of the same pressure and weak gradient on
one compact spatial support. Its actual three coordinate derivatives cost
ordinary source norms and converge strongly on the closed physical slab. -/
theorem acousticFluxPair_mollificationError_sobolev_of_closedSlab {T : ℝ} (hT : 0 < T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), c z ≠ 0)
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hA : ∀ t ∈ Icc 0 T, MemLp (fun x => acousticFluxPairMap (c (t,x)) (v (t,x))) ⊤ (volume : Measure Space))
    {K : Set Space} (hK : IsCompact K) (u : TimeL2 T EnergySpace)
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, x ∉ K → u t x = 0) :
    let τ := timeMeasure T
    let A (t : ℝ) := spatialCoefficientL2 (hA (projIcc 0 T hT.le t) (projIcc 0 T hT.le t).property)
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
  obtain ⟨χ,hχ,hχK,hOne⟩ := exists_spatialMollifierCoefficientCutoff hK
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let C (z : SpaceTime) := χ z.2 • acousticFluxPairMap (c z) (v z)
  have hC : ContDiffOn ℝ 1 C S :=
    ((hχ.of_le (by simp)).comp contDiff_snd).contDiffOn.smul (acousticFluxPairMap_contDiffOn hc hn hv)
  obtain ⟨hCs,hCd⟩ := closedSlab_spatialDerivative_continuousOn hT hC
  have hCZ (t : ℝ) (_ : t ∈ Icc 0 T) (x : Space) (hx : x ∉ tsupport χ) : C (t,x) = 0 := by
    dsimp only [C]
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact zero_smul ℝ (acousticFluxPairMap (c (t,x)) (v (t,x)))
  let P (t : ℝ) (x : Space) := C (projIcc 0 T hT.le t,x)
  have hP (t : ℝ) : MemLp (P t) ⊤ (volume : Measure Space) :=
    (hCs (projIcc 0 T hT.le t) (projIcc 0 T hT.le t).property).continuous.memLp_of_hasCompactSupport
      (hχK.smul_right (f' := fun x => acousticFluxPairMap (c (projIcc 0 T hT.le t,x)) (v (projIcc 0 T hT.le t,x))))
  have hP₀ (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : P t x = C (t,x) := by
    simp only [P,projIcc_of_mem hT.le ht]
  let M (t : ℝ) := spatialCoefficientL2 (hP t)
  have hC₀ : ContinuousOn C (Icc 0 T ×ˢ tsupport χ) :=
    hC.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))
  have hM : ContinuousOn M (Icc 0 T) :=
    continuousOn_spatialCoefficientL2_of_common_support (A := fun z => P z.1 z.2) isCompact_Icc hχK.isCompact
      (hC₀.congr (fun z hz => hP₀ z.1 hz.1 z.2))
      (fun t ht x hx => (hP₀ t ht x).trans (hCZ t ht x hx)) hP
  obtain ⟨E,hE,hE₀⟩ := spatialMollifier_commutator_timeL2_zero M hM u
  have hTime : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hER (n : ℕ) : ∀ᵐ t ∂τ, E n t = J n (A t (u t)) - A t (J n (u t)) := by
    filter_upwards [hE n,hu,hTime] with t he hu₀ ht
    apply he.trans
    symm
    apply spatialMollifier_coefficientError_eq_of_support n
      (hA (projIcc 0 T hT.le t) (projIcc 0 T hT.le t).property) (hP t) _ (u t) hu₀
    intro x hx
    change acousticFluxPairMap (c (projIcc 0 T hT.le t,x)) (v (projIcc 0 T hT.le t,x)) =
      χ x • acousticFluxPairMap (c (projIcc 0 T hT.le t,x)) (v (projIcc 0 T hT.le t,x))
    rw [hOne x hx,one_smul]
  have hD (i : Fin 3) : ∃ D : ℕ → TimeL2 T L²,
      (∀ n, ∀ᵐ t ∂τ, IsSpatialWeakDerivative (axis i) (E n t) (D n t)) ∧
      Tendsto D atTop (𝓝 0) := by
    obtain ⟨N,Ne,hN,_,hW,hDer,hLim⟩ := spatialMollificationError_derivative_timeL2_zero_of_compactCoefficient
      hT.le hχK.isCompact C hC₀ hCs (hCd.mono (prod_mono Subset.rfl (subset_univ _))) hCZ (axis i) u
    have hNM (t : ℝ) (ht : t ∈ Icc 0 T) : N t = M t := by
      apply ContinuousLinearMap.ext
      intro w
      apply Lp.ext
      filter_upwards [hN t ht w,spatialCoefficientL2_ae (hP t) w] with x hx hy
      change M t w x = P t x (w x) at hy
      rw [hP₀ t ht x] at hy
      exact hx.trans hy.symm
    refine ⟨fun n => boundedL2Multiplier (hW n) u,?_,hLim⟩
    intro n
    filter_upwards [hE n,hDer n,hTime] with t he hd ht
    rw [he]
    simpa only [hNM t ht] using hd
  choose D hDer hD₀ using hD
  refine ⟨E,D,hER,fun n i => hDer i n,?_,hE₀,hD₀⟩
  intro n
  exact spatialFluxError_sobolevSource (T := T) (E n) (fun i => D i n) (fun i => hDer i n)

end ChaplyginBlowup.Acoustic
